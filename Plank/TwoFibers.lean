module

public import Plank.Product

/-!
# Two tests with a common coordinate

The first test reads coordinates p and j, the second p and k. Keeping p
fixed lets us apply the two conditional count bounds successively.
-/

public section
namespace Plank.Atlas
open Plank.Product

private theorem one_fiber {d N : Nat} (xs : List Int) (p j : Fin d) (hjp : j ≠ p)
    (f : Int → Int → Bool) (R : Rat)
    (hf : ∀ y, (xs.countP (f y) : Rat) * N ≤ (xs.length : Rat) * R)
    (b : (Fin d → Int) → Bool) (hb : ∀ z x, b (update z j x) = b z) :
    ((draws xs d).countP (fun z => f (z p) (z j) && b z) : Rat) * N ≤
      ((draws xs d).countP b : Rat) * R := by
  obtain ⟨bases, hp⟩ := coordinate_fibers xs j
  rw [hp.countP_eq (fun z => f (z p) (z j) && b z), hp.countP_eq b]
  clear hp
  induction bases with
  | nil => simp
  | cons w ws ih =>
    have hrow :
        ((xs.map (update w j)).countP (fun z => f (z p) (z j) && b z) : Rat) * N ≤
          ((xs.map (update w j)).countP b : Rat) * R := by
      simp only [List.countP_map, Function.comp_def, update_other _ _ _ (Ne.symm hjp),
        update_self, hb]
      cases e : b w with
      | false => simp
      | true => simpa using hf (w p)
    rw [List.flatMap_cons, List.countP_append, List.countP_append, Rat.natCast_add,
      Rat.natCast_add, Rat.add_mul, Rat.add_mul]
    grind

/-- Two row estimates multiply even though the tests share the entry at p. -/
theorem two_fibers {d N : Nat} (xs : List Int) (p j k : Fin d)
    (hjp : j ≠ p) (hkp : k ≠ p) (hkj : k ≠ j)
    (f g : Int → Int → Bool) (R : Rat) (hR : 0 ≤ R)
    (h1 : ∀ y, (xs.countP (f y) : Rat) * N ≤ (xs.length : Rat) * R)
    (h2 : ∀ y, (xs.countP (g y) : Rat) * N ≤ (xs.length : Rat) * R) :
    ((draws xs d).countP (fun z => f (z p) (z j) && g (z p) (z k)) : Rat) * N * N ≤
      ((draws xs d).length : Rat) * R^2 := by
  have hj := one_fiber xs p j hjp f R h1 (fun z => g (z p) (z k)) (by
    intro z x
    rw [update_other z j x (Ne.symm hjp), update_other z j x hkj])
  have hk := one_fiber xs p k hkp g R h2 (fun _ => true) (fun _ _ => rfl)
  simp only [Bool.and_true, List.countP_true] at hk
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hj Rat.natCast_nonneg)
  rw [Rat.mul_assoc, Rat.mul_comm R, ← Rat.mul_assoc, Rat.pow_succ, Rat.pow_one, ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right hk hR

end Plank.Atlas
