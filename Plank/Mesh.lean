module
public import Plank.Slab
public import Plank.Reservoir

/-!
# Choosing a common mesh

For each ordered pair of distinct directions we need only finitely many
translations, one for each of the J narrow intervals that tile a wide
interval. We clear all their denominators simultaneously. With Q = D N,
lattice points are divided by 4 Q and offsets are multiplied by 4 D.
-/
@[expose] public section
namespace Plank
open Shells Lattice

def separation (q : Rat) (c v : Point) : Rat := q * radius c v / 2

def latticeRadius (s D : Nat) : Rat := 4 * (D:Rat) * ((s:Rat)+2)

def stepSize (J : Nat) (i : Fin J) (r : Rat) : Rat :=
  ((J:Rat)-1-2*(i.val:Rat))*r

structure Mesh (N s J : Nat) where
  q : Rat
  qpos : 0 < q
  qN : q * N = 1/4
  D : Nat
  pos : 0 < D
  shifts : ∀ c ∈ grid N, ∀ v ∈ grid N, 0 < radius c v → ∀ i : Fin J,
    ∃ h : Z,
      proj (Reservoir.normal q v) h = stepSize J i (latticeRadius s D) ∧
      proj (Reservoir.normal q c) h = 0 ∧
      (h.x:Rat).abs ≤ J*latticeRadius s D / separation q c v ∧
      (h.y:Rat).abs ≤ J*latticeRadius s D / separation q c v ∧
      (h.z:Rat).abs ≤ J*latticeRadius s D / separation q c v

namespace Mesh
variable {N s J : Nat}

abbrev Q (m : Mesh N s J) := m.D * N
abbrev r (m : Mesh N s J) := latticeRadius s m.D
abbrev u (m : Mesh N s J) := Reservoir.normal m.q

theorem r_one (m : Mesh N s J) : 1 ≤ m.r := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ m.D from m.pos)
  have hs := Rat.mul_nonneg (Rat.natCast_nonneg (a := m.D)) (Rat.natCast_nonneg (a := s))
  rw [Rat.natCast_ofNat] at h
  unfold r latticeRadius
  grind

theorem sep_info (m : Mesh N s J) {c v : Point} (hc : c ∈ grid N)
    (hv : v ∈ grid N) (hr : 0 < radius c v) :
    0 < separation m.q c v ∧ separation m.q c v ≤ 1 ∧
      8*(N:Rat) * separation m.q c v = (radius c v : Rat) := by
  have h1 := Rat.mul_pos m.qpos (Rat.natCast_pos.mpr hr)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (radius_lt hc hv))) (Rat.le_of_lt m.qpos)
  have h3 := m.qN
  have h4 := congrArg (fun z => z * (radius c v : Rat)) h3
  unfold separation
  have ha := Rat.div_mul_cancel (a:=m.q * radius c v) (b:=2) (by grind)
  have hb : (1:Rat) / 4 ≤ 1 := by grind
  have := Rat.le_trans (Rat.le_trans h2 (Std.le_of_eq h3)) hb
  exact ⟨by grind,by grind,by grind⟩

private theorem abs_step {r : Rat} (hr : 0 ≤ r) (i : Fin J) :
    (stepSize J i r).abs ≤ (J:Rat)*r := by
  have h0 : 0 ≤ (i.val:Rat)*r := Rat.mul_nonneg Rat.natCast_nonneg hr
  have h1 := Rat.natCast_le_natCast.mpr (show i.val+1 ≤ J from i.isLt)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 hr
  unfold stepSize
  rcases Rat.le_total (a:=0) (b:=((J:Rat)-1-2*i.val)*r) with h|h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

private theorem abs_scaled {z : Int} {a d b t : Rat} (hd : 0 < d)
    (hb : 0 ≤ b) (he : b*a = (z:Rat)) (ha : a.abs ≤ t.abs / d)
    {w : Rat} (ht : t.abs ≤ w) : (z:Rat).abs ≤ b*w/d := by
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  have h := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at h
  have hh := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h ht) hb
  have ae : (z:Rat).abs = b*a.abs := by
    rw [← he]
    rcases Rat.le_total (a:=0) (b:=a) with hp|hp
    · rw [Rat.abs_of_nonneg (Rat.mul_nonneg hb hp),Rat.abs_of_nonneg hp]
    · have hn := Rat.mul_le_mul_of_nonneg_left hp hb
      rw [Rat.abs_of_nonpos (by grind),Rat.abs_of_nonpos hp]
      grind
  rw [ae]
  grind

theorem exists_mesh (N s J : Nat) (hN : 0 < N) : Nonempty (Mesh N s J) := by
  let q := (1/4:Rat) / (N:Rat)
  have np := Rat.natCast_pos.mpr hN
  have qN : q * N = 1/4 := Rat.div_mul_cancel (Rat.ne_of_gt np)
  have qp : 0 < q := by
    apply Std.not_le.mp
    intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt np)
    grind
  let r₀ := 4*((s:Rat)+2)
  have hr₀ : 0 ≤ r₀ := by
    have : 0 ≤ (s:Rat) := Rat.natCast_nonneg
    unfold r₀
    grind
  let Index := Point × Point × Fin J
  let ids : List Index := (grid N).flatMap fun c =>
    (grid N).flatMap fun v => (List.finRange J).map fun i => (c,v,i)
  let ok := fun z : Index => z.1 ∈ grid N ∧ z.2.1 ∈ grid N ∧ 0 < radius z.1 z.2.1
  let t := fun z : Index => stepSize J z.2.2 r₀
  let bound := fun z : Index => (t z).abs / separation q z.1 z.2.1
  have shifts (z : Index) : ∃ x : Vec3 Rat, ok z →
      dot (Reservoir.normal q z.1) x = 0 ∧ dot (Reservoir.normal q z.2.1) x = t z ∧
      x.x.abs ≤ bound z ∧ x.y.abs ≤ bound z ∧ x.z.abs ≤ bound z := by
    by_cases h : ok z
    · obtain ⟨x,hx⟩ := Reservoir.translate qp qN h.1 h.2.1 h.2.2 (t z)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨⟨0,0,0⟩,fun hz => (h hz).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice shifts
  obtain ⟨D,hD,hclear⟩ := Shift.common_denominator (ids.map f)
  refine ⟨q,qp,qN,D,hD,?_⟩
  intro c hc v hv hcv i
  let z : Index := (c,v,i)
  have hz : z ∈ ids := List.mem_flatMap.mpr
    ⟨c,hc,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩⟩
  obtain ⟨b,hx,hy,hw⟩ := hclear (f z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨hu,hv',h₁,h₂,h₃⟩ := hf z ⟨hc,hv,hcv⟩
  have aux (u : Vec3 Rat) : proj u b = (D:Rat) * dot u (f z) := by
    unfold proj dot
    rw [← hx,← hy,← hw]
    grind
  have hd : 0 < separation q c v := by
    have := Rat.mul_pos qp (Rat.natCast_pos.mpr hcv)
    unfold separation
    grind
  have ht : (t z).abs ≤ (J:Rat)*r₀ := abs_step hr₀ i
  have HB : (J:Rat)*latticeRadius s D / separation q c v =
      (D:Rat)*((J:Rat)*r₀) / separation q c v := by
    unfold latticeRadius r₀
    congr 1
    grind
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · rw [aux,show dot (Reservoir.normal q v) (f z) = stepSize J i r₀ from hv']
    unfold stepSize r₀ latticeRadius
    grind
  · rw [aux,show dot (Reservoir.normal q c) (f z) = 0 from hu,Rat.mul_zero]
  · rw [HB]; exact abs_scaled hd Rat.natCast_nonneg hx h₁ ht
  · rw [HB]; exact abs_scaled hd Rat.natCast_nonneg hy h₂ ht
  · rw [HB]; exact abs_scaled hd Rat.natCast_nonneg hw h₃ ht

end Mesh
end Plank
