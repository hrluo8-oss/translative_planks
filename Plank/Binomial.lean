module
public import Plank.Witnesses

/-!
# A binomial identity for the witness count

Pascal's rule splits the weighted sum according to whether the final index
is among the tested indices. If it is omitted, it contributes a factor D.
-/

public section

namespace Plank

private theorem choose_above {n k : Nat} (h : n < k) : chooseCount n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [chooseCount, ih (by omega), ih (by omega)]

private theorem sum_map_plus (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_times (xs : List Nat) (f : Nat → Nat) (D : Nat) :
    (xs.map (fun i => f i * D)).sum = (xs.map f).sum * D := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem pascal_sum (n : Nat) (f : Nat → Nat) :
    ((List.range (n+2)).map fun k => chooseCount (n+1) k * f k).sum =
      ((List.range (n+1)).map fun k => chooseCount n k * f k).sum +
      ((List.range (n+1)).map fun k => chooseCount n k * f (k+1)).sum := by
  have h : ((List.range (n+2)).map fun k => chooseCount n k * f k).sum =
      ((List.range (n+1)).map fun k => chooseCount n k * f k).sum := by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_singleton,
      choose_above (n := n) (k := n+1) (by omega), Nat.zero_mul, Nat.add_zero]
  rw [← h, List.range_succ_eq_map (n := n+1)]
  have map_succ (g : Nat → Nat) (xs : List Nat) :
      (xs.map Nat.succ).map g = xs.map (fun i => g (i + 1)) := by
    rw [List.map_map]
    rfl
  simp only [List.map_cons, List.sum_cons, map_succ,
    chooseCount, Nat.add_mul]
  rw [sum_map_plus _ (fun i => chooseCount n (i + 1) * f (i + 1))
    (fun i => chooseCount n i * f (i + 1))]
  exact (Nat.add_assoc _ _ _).symm

/-- The binomial theorem with the second variable equal to one. -/
theorem binomial_sum (n D : Nat) :
    ((List.range (n+1)).map fun ℓ => chooseCount n ℓ * D^(n-ℓ)).sum = (D+1)^n := by
  induction n with
  | zero => simp [List.range_succ_eq_map, chooseCount]
  | succ n ih =>
    rw [pascal_sum n (fun k => D ^ (n+1-k))]
    have h :
        ((List.range (n+1)).map fun k => chooseCount n k * D^(n+1-k)) =
        ((List.range (n+1)).map fun k => chooseCount n k * D^(n-k) * D) := by
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range.mp hk
      rw [Nat.succ_sub (by omega), Nat.pow_succ, Nat.mul_assoc]
    rw [h, sum_map_times _ (fun k => chooseCount n k * D^(n-k)) D]
    simp only [Nat.succ_sub_succ, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one]

end Plank
