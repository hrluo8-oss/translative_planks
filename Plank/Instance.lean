module
public import Plank.Cloud
public import Plank.Correlations
public import Plank.SizeBounds
public import Plank.ScalePairs
public import Plank.Realize
public import Plank.Assemble

/-!
# The local estimates on a common list of points

The same list realizes the tent weights for all offsets. For directions
in distinct grid cells the determinant gives the required decay in their
grid distance. A single-plank bound handles repeated cells.
-/
@[expose] public section
namespace Plank.Mesh
open Lattice Shells Scale Sampling
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

variable {s : Nat} (m : Mesh (n s) s (J s)) (p : Cloud m.Q)

def hit (c : Point) (g : Slot (n s)) (x : Z) : Bool :=
  slab (m.u c) (4*(m.D:Rat)*slotValue g) m.r x

def wide (c : Point) (g : Slot (n s)) (x : Z) : Bool :=
  slab (m.u c) (4*(m.D:Rat)*slotValue g) ((J s:Rat)*m.r) x

private theorem radius_nonneg : 0 ≤ m.r := Rat.le_trans (by decide) m.r_one

private theorem radius_le : m.r ≤ (m.D:Rat)*(T s:Rat) := by
  have ha := m.radius_nonneg
  have hb := m.radius_bound
  grind

theorem nested (c : Point) (g : Slot (n s)) (x : Z) :
    m.hit c g x = true → m.wide c g x = true := by
  have hj : (1:Rat) ≤ (J s:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ J s from J_pos s)
  apply slab_mono
  simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hj m.radius_nonneg

theorem average {c : Point} (hc : c ∈ grid (n s)) (g : Slot (n s)) :
    n s * p.points.countP (m.wide c g) ≤ p.points.length * (params s p.points.length).L := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,← incidence_sum,p.sum,p.size]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (wide_mass (4*(m.D:Rat)*slotValue g) m.Q_pos (J_pos s)
      (Reservoir.vertical m.qpos m.qN hc) m.r_one) Rat.natCast_nonneg)
    (m.wide_bound p.points.length)

private theorem relax_mass {q r : Rat} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    250*q^5*r ≤ 500*q^5*r := by
  have h := Rat.mul_nonneg (Rat.pow_nonneg (n := 5) hq) hr
  grind

theorem mass {c : Point} (hc : c ∈ grid (n s)) (g : Slot (n s)) :
    (p.points.map (fun x => (signal (params s p.points.length) m.hit m.wide c g x).abs)).sum ≤
      (params s p.points.length).K := by
  change (p.points.map (fun x => (value (J s) (m.u c) (4*(m.D:Rat)*slotValue g) m.r x).abs)).sum ≤
    (p.points.length:Rat)/(T s:Rat)^511
  rw [p.sum,p.size]
  exact Rat.le_trans (value_mass _ m.Q_pos (J_pos s) (Reservoir.vertical m.qpos m.qN hc) m.r_one)
    (Rat.le_trans (relax_mass Rat.natCast_nonneg m.radius_nonneg) m.single_bound.1)

private theorem distance {c v : Point} (hc : c ∈ grid (n s)) (hv : v ∈ grid (n s))
    (hr : 0 < radius c v) :
    Rows.dist c v = 8 * (T s:Rat)^512 * separation m.q c v := by
  rw [Rows.dist_of_pos hr, ← (m.sep_info hc hv hr).2.2,
    show (n s:Rat) = (T s:Rat)^512 by rw [n,Rat.natCast_pow]]

theorem overlap {c v : Point} (hc : c ∈ grid (n s)) (hv : v ∈ grid (n s))
    (g h : Slot (n s)) :
    oscillation p.points (signal (params s p.points.length) m.hit m.wide c g)
      (fun x (_ : Unit) => m.wide v h x) () ≤
        (p.points.length:Rat) / ((T s:Rat)^488 * Rows.dist c v) := by
  let a := 4*(m.D:Rat)*slotValue g
  let b := 4*(m.D:Rat)*slotValue h
  change (p.points.map (fun x => (value (J s) (m.u c) a m.r x).abs *
      (if slab (m.u v) b ((J s:Rat)*m.r) x then 2 else 0))).sum ≤ _
  rw [p.sum,p.size]
  have hu := Reservoir.vertical m.qpos m.qN hc
  by_cases he : radius c v = 0
  · rw [Rows.dist, ite_eq_left he, Rat.mul_one]
    exact Rat.le_trans (overlap_diag (v := m.u v) a b m.Q_pos (J_pos s) hu m.r_one)
      m.single_bound.2
  have hr := Nat.pos_of_ne_zero he
  obtain ⟨hd,hd1,_⟩ := m.sep_info hc hv hr
  apply Rat.le_trans (overlap_det a b m.Q_pos (J_pos s) hu
    (Reservoir.vertical m.qpos m.qN hv) m.r_one hd hd1
    (Reservoir.separated m.qpos m.qN hc hv))
  rw [show (J s:Rat) = (T s:Rat)^16 by rw [J,Rat.natCast_pow]]
  exact Rows.overlap_scale (big s) (Rat.natCast_pos.mpr m.pos) m.Q_eq m.radius_nonneg
    m.radius_le hd (m.distance hc hv hr)

theorem correlation {c v : Point} (hc : c ∈ grid (n s)) (hv : v ∈ grid (n s))
    (g h : Slot (n s)) :
    weighted p.points (signal (params s p.points.length) m.hit m.wide c g)
      (signal (params s p.points.length) m.hit m.wide v h) ≤
        (p.points.length:Rat) / ((T s:Rat)^488 * Rows.dist c v ^ 2) := by
  let a := 4*(m.D:Rat)*slotValue g
  let b := 4*(m.D:Rat)*slotValue h
  change (p.points.map (fun x => value (J s) (m.u c) a m.r x *
    value (J s) (m.u v) b m.r x)).sum ≤ _
  rw [p.sum,p.size]
  have hu := Reservoir.vertical m.qpos m.qN hc
  by_cases he : radius c v = 0
  · rw [Rows.dist, ite_eq_left he, show (1:Rat)^2 = 1 by decide, Rat.mul_one]
    exact Rat.le_trans (corr_diag (v := m.u v) a b m.Q_pos (J_pos s) hu m.r_one)
      (Rat.le_trans (relax_mass Rat.natCast_nonneg m.radius_nonneg) m.single_bound.2)
  have hr := Nat.pos_of_ne_zero he
  obtain ⟨hd,hd1,_⟩ := m.sep_info hc hv hr
  apply Rat.le_trans (corr_det a b m.Q_pos (J_pos s) hu
    (Reservoir.vertical m.qpos m.qN hv) m.r_one hd hd1
    (Reservoir.separated m.qpos m.qN hc hv) (fun _ => m.shifts c hc v hv hr))
  rw [show (J s:Rat) = (T s:Rat)^16 by rw [J,Rat.natCast_pow]]
  exact Rows.corr_scale (big s) (Rat.natCast_pos.mpr m.pos) m.Q_eq m.radius_nonneg
    m.radius_le hd (m.distance hc hv hr)

end Plank.Mesh
