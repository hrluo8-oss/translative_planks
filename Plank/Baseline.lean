module
public import Std

/-!
# A lower bound for the uncovered fraction

At a point covered by t widened planks, the probability of surviving an
independent deletion experiment is q^t, where q is the probability of omitting
a plank. The line through the two successive values at L and L+1 lies below
all the values at integer arguments. Summing the line gives a finite form
of Jensen's inequality, without exponentiation by noninteger powers.
-/

public section

namespace Plank.Baseline

variable {q : Rat} {X : Type u}

private theorem error_nonneg (hq : 0 ≤ q) (k j : Nat) :
    0 ≤ (k : Rat) * ((1 - q) * (1 - q)) * q ^ j := by
  have hs : 0 ≤ (1 - q) * (1 - q) := by
    have := Lean.Grind.OrderedRing.sq_nonneg (a := 1 - q)
    grind
  exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hs) (Rat.pow_nonneg hq)

private theorem right (hq : 0 ≤ q) (L k : Nat) :
    q ^ L - (k : Rat) * (1 - q) * q ^ L ≤ q ^ (L + k) := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have hm := Rat.mul_le_mul_of_nonneg_right ih hq
    have he := error_nonneg hq k L
    rw [← Nat.add_assoc, Rat.pow_succ q (L + k), Rat.natCast_add k 1]
    grind

private theorem left (hq : 0 ≤ q) (t k : Nat) :
    q ^ (t + k) + (k : Rat) * (1 - q) * q ^ (t + k) ≤ q ^ t := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have he := error_nonneg hq (k + 1) (t + k)
    rw [Rat.natCast_add] at he
    rw [← Nat.add_assoc, Rat.pow_succ q (t + k), Rat.natCast_add k 1]
    grind

/-- The supporting line at the integer L. Subtraction takes place in Rat,
so the correction term is allowed to be negative. -/
theorem tangent (hq : 0 ≤ q) (t L : Nat) :
    q ^ L + ((L : Rat) - (t : Rat)) * (1 - q) * q ^ L ≤ q ^ t := by
  rcases Nat.le_total t L with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hl := left hq t k
    rw [Rat.natCast_add]
    grind
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hr := right hq L k
    rw [Rat.natCast_add]
    grind

/-- Keep the full correction term when summing the supporting line. -/
theorem sum_tangent (hq : 0 ≤ q) (xs : List X) (T : X → Nat) (L : Nat) :
    (xs.length : Rat) * q ^ L +
      ((xs.length : Rat) * (L : Rat) - ((xs.map T).sum : Rat)) * (1 - q) * q ^ L ≤
    (xs.map fun x => q ^ T x).sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    have hx := tangent hq (T x) L
    simp only [List.length_cons, List.map_cons, List.sum_cons, Rat.natCast_add]
    grind

/-- If the average multiplicity is at most L and q lies in [0,1], the average
survival probability is at least q^L. Both means are cross-multiplied. -/
theorem jensen (hq : 0 ≤ q) (hq' : q ≤ 1) (xs : List X) (T : X → Nat) (L : Nat)
    (hmean : (xs.map T).sum ≤ xs.length * L) :
    (xs.length : Rat) * q ^ L ≤ (xs.map fun x => q ^ T x).sum := by
  have h := Rat.natCast_le_natCast.mpr hmean
  rw [Rat.natCast_mul] at h
  have hgap : 0 ≤ (xs.length : Rat) * (L : Rat) - ((xs.map T).sum : Rat) := by grind
  have he := Rat.mul_nonneg (Rat.mul_nonneg hgap (show 0 ≤ 1 - q by grind))
    (Rat.pow_nonneg (n := L) hq)
  have hs := sum_tangent hq xs T L
  grind

end Plank.Baseline
