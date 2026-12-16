module
public import Plank.Shift
public import Plank.Certificate

/-!
# Clearing denominators after finding the tuple

The tuple and every potential witness are rational vectors. Their coordinates
can be cleared by one denominator. Dot products then acquire the same factor
D², independent of both the normal and the placement.
-/
@[expose] public section
namespace Plank

private def Represents (D : Nat) (u : Vec3 Rat) (v : Vec3 Int) : Prop :=
  (D:Rat)*u.x = v.x ∧ (D:Rat)*u.y = v.y ∧ (D:Rat)*u.z = v.z

private theorem Represents.dot_eq {D : Nat} {u x : Vec3 Rat} {v w : Vec3 Int}
    (hu : Represents D u v) (hx : Represents D x w) :
    ((dot v w : Int) : Rat) = dot u x * (D:Rat)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hu
  obtain ⟨h₄,h₅,h₆⟩ := hx
  simp only [dot, Rat.intCast_add, Rat.intCast_mul, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆]
  grind

private theorem Represents.outside {N D s : Nat} {j : Slot N}
    {u x : Vec3 Rat} {v w : Vec3 Int} (hu : Represents D u v)
    (hx : Represents D x w) (hd : 0 < (D:Rat)^2)
    (ho : Outside ((N:Rat)*dot u x) (slotValue j) ((s:Rat)+1)) :
    Outside ((N:Int) * dot v w)
      (((j.val:Int) - (N:Int)) * (D:Int)^2)
      (((s:Int) + 1) * (D:Int)^2) := by
  unfold slotValue at ho
  rcases ho with h|h
  · left
    apply Rat.intCast_lt_intCast.mp
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_pow,
      Rat.intCast_natCast, Rat.intCast_one, hu.dot_eq hx]
    have := Rat.mul_lt_mul_of_pos_right h hd
    grind
  · right
    apply Rat.intCast_lt_intCast.mp
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_pow,
      Rat.intCast_natCast, Rat.intCast_one, hu.dot_eq hx]
    have := Rat.mul_lt_mul_of_pos_right h hd
    grind

/-- Convert rational grid gaps with a finite pool of witness points to
integer certificates, preserving the extra unit of scaled clearance. -/
theorem certificate_of_rational {N s : Nat} (u : Fin N → Vec3 Rat) (xs : List (Vec3 Rat))
    (hu : ∀ i, UnitVec (u i))
    (hgap : ∀ j : Fin N → Slot N, ∃ x ∈ xs, InBall x ∧
      ∀ i, Outside ((N:Rat)*dot (u i) x) (slotValue (j i)) ((s:Rat)+1)) :
    ∃ (D : Nat) (v : Fin N → Vec3 Int), GridCertificate N s D v := by
  obtain ⟨D,hD,h⟩ := Shift.common_denominator (((List.finRange N).map u) ++ xs)
  have hd : 0 < (D:Rat)^2 := Rat.pow_pos (Rat.natCast_pos.mpr hD)
  have hi (i : Fin N) : ∃ y, Represents D (u i) y :=
    h (u i) (List.mem_append_left xs (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice hi
  refine ⟨D,v,hD,?_,?_⟩
  · intro i
    apply Rat.intCast_inj.mp
    have he : dot (u i) (u i) = 1 := hu i
    rw [(hv i).dot_eq (hv i),he,Rat.one_mul,Rat.intCast_pow,Rat.intCast_natCast]
  · intro j
    obtain ⟨x,hx,hball,hout⟩ := hgap j
    obtain ⟨w,hw⟩ := h x (List.mem_append_right _ hx)
    have hr : Represents D x w := hw
    refine ⟨w,?_,fun i => (hv i).outside hr hd (hout i)⟩
    apply Rat.intCast_le_intCast.mp
    rw [hr.dot_eq hr,Rat.intCast_pow,Rat.intCast_natCast]
    have he : dot x x ≤ 1 := hball
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hd)

end Plank
