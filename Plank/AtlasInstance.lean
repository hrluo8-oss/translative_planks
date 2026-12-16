module
public import Plank.AtlasMesh
public import Plank.GeneralCorr
public import Plank.TensorLocal
public import Plank.ScalePairs

/-!
# The estimates for arbitrary directions

We fix the product of lattice clouds once and for all. To test a pair
of planks we choose a coordinate plane in which its projected determinant
is large. The other coordinates change only the two offsets.
-/
@[expose] public section
namespace Plank.Atlas.Mesh
open Lattice Scale Sampling Replacement
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

variable {d s : Nat} {us : List (Fin d → Rat)} (m : Mesh s us) (c : Cloud m.Q)

def offset (g : Slot (n s)) : Rat := 4*(d:Rat)^3*m.D*slotValue g
def hit (u : Fin d → Rat) (g : Slot (n s)) := strip u (m.offset g) m.r
def wide (u : Fin d → Rat) (g : Slot (n s)) := strip u (m.offset g) ((J s:Rat)*m.r)

private theorem rnonneg : 0 ≤ m.r := Rat.le_trans (by decide) m.r_one
private theorem rup : m.r ≤ (m.D:Rat)*(T s:Rat) := by
  have := m.rnonneg
  have := m.radius_bound
  grind

theorem nested (u : Fin d → Rat) (g : Slot (n s)) (x : Axis d → Z) :
    m.hit u g x = true → m.wide u g x = true := by
  have hj : (1:Rat) ≤ (J s:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ J s from J_pos s)
  have h := Rat.mul_le_mul_of_nonneg_right hj m.rnonneg
  rw [Rat.one_mul] at h
  simp only [hit,wide,strip,decide_eq_true_eq]
  grind

local notation "pts" => tensor d c.points

theorem average {u : Fin d → Rat} (hu : Good u) (g : Slot (n s)) :
    n s * (pts).countP (m.wide u g) ≤ (pts).length * (params s (pts).length).L := by
  obtain ⟨p,hp⟩ := hu.2
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_mul, ← strip_count]
  let L : Rat := (params s (pts).length).L
  have hn := Rat.natCast_pos.mpr (n_pos s)
  have hl : ((pts).map fun x => I (m.wide u g x)).sum ≤
      ((pts).length:Rat) * (L / (n s:Rat)) := by
    apply tensor_bound c.points (p,p)
    intro w
    change (c.points.map fun x =>
      I (strip u (m.offset g) ((J s:Rat)*m.r) (vary (p,p) w x))).sum ≤ _
    simp only [strip_vary]
    rw [c.sum,c.size]
    apply Rat.le_trans (GeneralLattice.wide_mass _ m.Q_pos (J_pos s) hp m.r_one)
    apply Rat.le_of_mul_le_mul_right _ hn
    rw [Rat.mul_assoc ((m.Q:Rat)^6), Rat.div_mul_cancel (Rat.ne_of_gt hn), Rat.mul_comm]
    exact m.wide_bound (pts).length
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt hn))
  rw [Rat.mul_comm,Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hn)]
  exact Rat.le_refl

private theorem relax {q r : Rat} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    250*q^5*r ≤ 500*q^5*r := by
  have := Rat.mul_nonneg (Rat.pow_nonneg (n := 5) hq) hr
  grind

theorem mass {u : Fin d → Rat} (hu : Good u) (g : Slot (n s)) :
    ((pts).map (fun x => (signal (params s (pts).length) m.hit m.wide u g x).abs)).sum ≤
      (params s (pts).length).K := by
  obtain ⟨p,hp⟩ := hu.2
  change ((pts).map fun x => (discrepancy (J s) u (m.offset g) m.r x).abs).sum ≤
    ((pts).length:Rat)/(T s:Rat)^511
  apply fiber c (p,p)
  intro w
  simp only [discrepancy_vary]
  rw [c.sum]
  exact Rat.le_trans (GeneralLattice.value_mass _ m.Q_pos (J_pos s) hp m.r_one)
    (Rat.le_trans (relax Rat.natCast_nonneg m.rnonneg) m.single_bound.1)

private theorem distance (s : Nat) (u v : Fin d → Rat) :
    dist (n s) u v = 8 * (T s:Rat)^512 * sep (n s) u v := by
  have h := (sep_eq (n_pos s) u v).symm
  rwa [show (n s:Rat) = (T s:Rat)^512 by rw [n,Rat.natCast_pow]] at h

variable {u v : Fin d → Rat} (hu : u ∈ us) (hv : v ∈ us)
    (gu : Good u) (gv : Good v)
include hu hv gu gv

theorem overlap (g h : Slot (n s)) :
    oscillation pts (signal (params s (pts).length) m.hit m.wide u g)
      (fun x (_ : Unit) => m.wide v h x) () ≤
        ((pts).length:Rat) / ((T s:Rat)^488 * dist (n s) u v) := by
  change ((pts).map fun x => (discrepancy (J s) u (m.offset g) m.r x).abs *
      (if strip v (m.offset h) ((J s:Rat)*m.r) x then 2 else 0)).sum ≤ _
  by_cases hlt : 1 < dist (n s) u v
  · obtain ⟨p,j,hp,_,hd,hd1,hdet,_⟩ := m.shifts u hu v hv gu gv hlt
    apply fiber c (p,j)
    intro w
    simp only [discrepancy_vary,strip_vary]
    rw [c.sum]
    apply Rat.le_trans (GeneralLattice.overlap_det _ _ m.Q_pos (J_pos s) hp (gv.1 p)
      m.r_one hd hd1 (Or.inl hdet))
    rw [show (J s:Rat) = (T s:Rat)^16 by rw [J,Rat.natCast_pow]]
    exact Rows.overlap_scale (Plank.Mesh.big s) (Rat.natCast_pos.mpr m.pos) m.Q_eq
      m.rnonneg m.rup hd (distance s u v)
  · obtain ⟨p,hp⟩ := gu.2
    have := dist_ge (n s) u v
    rw [show dist (n s) u v = 1 by grind, Rat.mul_one]
    apply fiber c (p,p)
    intro w
    simp only [discrepancy_vary,strip_vary]
    rw [c.sum]
    exact Rat.le_trans (GeneralLattice.overlap_diag _ _ m.Q_pos (J_pos s) hp m.r_one)
      m.single_bound.2

theorem correlation (g h : Slot (n s)) :
    weighted pts (signal (params s (pts).length) m.hit m.wide u g)
      (signal (params s (pts).length) m.hit m.wide v h) ≤
      ((pts).length:Rat) / ((T s:Rat)^488 * dist (n s) u v ^ 2) := by
  change ((pts).map fun x => discrepancy (J s) u (m.offset g) m.r x *
    discrepancy (J s) v (m.offset h) m.r x).sum ≤ _
  by_cases hlt : 1 < dist (n s) u v
  · obtain ⟨p,j,hp,_,hd,hd1,hdet,shifts⟩ := m.shifts u hu v hv gu gv hlt
    apply fiber c (p,j)
    intro w
    simp only [discrepancy_vary]
    rw [c.sum]
    apply Rat.le_trans (GeneralLattice.corr_det _ _ m.Q_pos (J_pos s) hp (gv.1 p)
      m.r_one hd hd1 (Or.inl hdet) (fun _ => shifts))
    rw [show (J s:Rat) = (T s:Rat)^16 by rw [J,Rat.natCast_pow]]
    exact Rows.corr_scale (Plank.Mesh.big s) (Rat.natCast_pos.mpr m.pos) m.Q_eq
      m.rnonneg m.rup hd (distance s u v)
  · obtain ⟨p,hp⟩ := gu.2
    have := dist_ge (n s) u v
    rw [show dist (n s) u v = 1 by grind,show (1:Rat)^2 = 1 by decide,Rat.mul_one]
    apply fiber c (p,p)
    intro w
    simp only [discrepancy_vary]
    rw [c.sum]
    exact Rat.le_trans (GeneralLattice.corr_diag _ _ m.Q_pos (J_pos s) hp m.r_one)
      (Rat.le_trans (relax Rat.natCast_nonneg m.rnonneg) m.single_bound.2)

end Plank.Atlas.Mesh
