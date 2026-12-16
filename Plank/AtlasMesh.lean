module
public import Plank.Angles
public import Plank.SizeBounds
import all Plank.Mesh
import all Plank.Shift
import all Plank.SizeBounds

/-!
# A single lattice for all pairs of normals

Once a pair of coordinates has been chosen, a shift in that plane can
fix the first projection and translate the second. For a finite list of
normals only finitely many such shifts are needed, so one denominator
works for every pair and every step.
-/

@[expose] public section
namespace Plank.Atlas
open Scale Lattice
variable {d : Nat}
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

structure Mesh (s : Nat) (us : List (Fin d → Rat)) where
  D : Nat
  pos : 0 < D
  shifts : ∀ u ∈ us, ∀ v ∈ us, Good u → Good v → 1 < dist (n s) u v →
    ∃ p j, u p = 1 ∧ j ≠ p ∧ 0 < sep (n s) u v ∧ sep (n s) u v ≤ 1 ∧
      sep (n s) u v ≤ ((plane u p j).x*(plane v p j).z - (plane u p j).z*(plane v p j).x).abs ∧
      ∀ i : Fin (J s), ∃ h : Z,
        proj (plane v p j) h = stepSize (J s) i (latticeRadius s D) ∧
        proj (plane u p j) h = 0 ∧
        (h.x:Rat).abs ≤ (J s:Rat)*latticeRadius s D / sep (n s) u v ∧
        (h.y:Rat).abs ≤ (J s:Rat)*latticeRadius s D / sep (n s) u v ∧
        (h.z:Rat).abs ≤ (J s:Rat)*latticeRadius s D / sep (n s) u v

namespace Mesh

private theorem translate {u v : Fin d → Rat} {p j : Fin d} {δ : Rat}
    (hu : Good u) (hd : 0 < δ)
    (hdet : δ ≤ ((plane u p j).x*(plane v p j).z - (plane u p j).z*(plane v p j).x).abs)
    (t : Rat) :
    ∃ x : Vec3 Rat, dot (plane u p j) x = 0 ∧ dot (plane v p j) x = t ∧
      x.x.abs ≤ t.abs/δ ∧ x.y.abs ≤ t.abs/δ ∧ x.z.abs ≤ t.abs/δ := by
  obtain ⟨q,hq,hb,h⟩ := Shift.factor hd hdet t
  have hp := hu.1 p
  refine ⟨⟨-u p*q,0,u j*q⟩,?_,?_,h _ (by grind),?_,h _ (hu.1 j)⟩
  · simp only [dot]; grind
  · simp only [dot] at hq ⊢
    grind
  · exact Rat.abs_zero ▸ hb

theorem exists_mesh (s : Nat) (us : List (Fin d → Rat)) : Nonempty (Mesh s us) := by
  let r₀ := 4*((s:Rat)+2)
  have hr₀ : 0 ≤ r₀ := by
    have : 0 ≤ (s:Rat) := Rat.natCast_nonneg
    unfold r₀
    grind
  let Index := (Fin d → Rat) × (Fin d → Rat) × Fin d × Fin d × Fin (J s)
  let ids : List Index := us.flatMap fun u => us.flatMap fun v =>
    (List.finRange d).flatMap fun p => (List.finRange d).flatMap fun j =>
      (List.finRange (J s)).map fun i => (u,v,p,j,i)
  let U (z : Index) := plane z.1 z.2.2.1 z.2.2.2.1
  let V (z : Index) := plane z.2.1 z.2.2.1 z.2.2.2.1
  let δ (z : Index) := sep (n s) z.1 z.2.1
  let ok (z : Index) := Good z.1 ∧ δ z ≤ ((U z).x*(V z).z - (U z).z*(V z).x).abs
  let t (z : Index) := stepSize (J s) z.2.2.2.2 r₀
  let bound (z : Index) := (t z).abs / δ z
  have shifts (z : Index) : ∃ x : Vec3 Rat, ok z →
      dot (U z) x = 0 ∧ dot (V z) x = t z ∧
      x.x.abs ≤ bound z ∧ x.y.abs ≤ bound z ∧ x.z.abs ≤ bound z := by
    by_cases h : ok z
    · obtain ⟨x,hx⟩ := translate (v:=z.2.1) (p:=z.2.2.1) (j:=z.2.2.2.1)
        h.1 (sep_pos (n_pos s) _ _) h.2 (t z)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨⟨0,0,0⟩,fun hz => (h hz).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice shifts
  obtain ⟨D,hD,hclear⟩ := Shift.common_denominator (ids.map f)
  refine ⟨D,hD,?_⟩
  intro u hu v hv hgu hgv huv
  obtain ⟨p,j,hp,hj,hd1,hdet⟩ := plane_minor (n_pos s) hgu hgv huv
  have hd := sep_pos (n_pos s) u v
  refine ⟨p,j,hp,hj,hd,hd1,hdet,?_⟩
  intro i
  let z : Index := (u,v,p,j,i)
  have hz : z ∈ ids := List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,
    List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩⟩⟩⟩
  obtain ⟨b,hx,hy,hw⟩ := hclear (f z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨hu',hv',h₁,h₂,h₃⟩ := hf z ⟨hgu,hdet⟩
  have aux (w : Vec3 Rat) : proj w b = (D:Rat) * dot w (f z) := by
    unfold proj dot
    rw [← hx,← hy,← hw]
    grind
  have ht : (t z).abs ≤ (J s:Rat)*r₀ := Plank.Mesh.abs_step hr₀ i
  have HB : (J s:Rat)*latticeRadius s D / sep (n s) u v =
      (D:Rat)*((J s:Rat)*r₀) / sep (n s) u v := by
    unfold latticeRadius r₀
    apply congrArg (fun x : Rat => x / sep (n s) u v)
    grind
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · rw [aux,show dot (plane v p j) (f z) = stepSize (J s) i r₀ from hv']
    unfold stepSize r₀ latticeRadius
    grind
  · rw [aux,show dot (plane u p j) (f z) = 0 from hu',Rat.mul_zero]
  · rw [HB]; exact Plank.Mesh.abs_scaled hd Rat.natCast_nonneg hx h₁ ht
  · rw [HB]; exact Plank.Mesh.abs_scaled hd Rat.natCast_nonneg hy h₂ ht
  · rw [HB]; exact Plank.Mesh.abs_scaled hd Rat.natCast_nonneg hw h₃ ht

variable {s : Nat} {us : List (Fin d → Rat)} (m : Mesh s us)

abbrev Q := m.D * n s
abbrev r := latticeRadius s m.D

theorem Q_pos : 0 < m.Q := Nat.mul_pos m.pos (n_pos s)

theorem Q_eq : (m.Q:Rat) = (m.D:Rat)*(T s:Rat)^512 := by
  unfold Q n
  rw [Rat.natCast_mul,Rat.natCast_pow]

theorem r_one : 1 ≤ m.r := by
  have h := Rat.natCast_le_natCast.mpr (show 1 ≤ m.D from m.pos)
  have hs := Rat.mul_nonneg (Rat.natCast_nonneg (a := m.D)) (Rat.natCast_nonneg (a := s))
  rw [Rat.natCast_ofNat] at h
  unfold r latticeRadius
  grind

theorem radius_bound : 500*m.r ≤ (m.D:Rat)*(T s:Rat) := by
  have h : 2000*(s+2) ≤ T s := Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (T_ge s)
  have hh := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hh
  have := Rat.mul_le_mul_of_nonneg_left hh (Rat.natCast_nonneg (a:=m.D))
  unfold r latticeRadius
  grind

theorem single_bound :
    500*(m.Q:Rat)^5*m.r ≤ (m.Q:Rat)^6/(T s:Rat)^511 ∧
    500*(m.Q:Rat)^5*m.r ≤ (m.Q:Rat)^6/(T s:Rat)^488 :=
  Plank.Mesh.single_scalar (Rat.le_trans (by grind) (Plank.Mesh.big s))
    m.Q_eq m.radius_bound Rat.natCast_nonneg

theorem wide_bound (size : Nat) : (n s:Rat) * (125*(m.Q:Rat)^5*((J s:Rat)*m.r)) ≤
    (m.Q:Rat)^6 * ((params s size).L:Rat) := by
  simp only [params,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add]
  have hs : (0:Rat) ≤ (s:Rat)+2 := by
    have : (0:Rat) ≤ (s:Rat) := Rat.natCast_nonneg
    grind
  exact Plank.Mesh.wide_scalar hs Rat.natCast_nonneg rfl

end Mesh
end Plank.Atlas
