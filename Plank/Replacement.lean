module
public import Plank.Sampling

/-!
# Replacing a plank in a finite incidence model

For a list of test points, Ψ is the unnormalized expected number of uncovered
points. Indices in S keep their narrow planks. At other indices we retain the
wider plank independently with the specified probability. The one-coordinate
difference is exactly a weighted sum of the targets of the sampling lemma.
-/

@[expose] public section

namespace Plank.Replacement

open Plank.Sampling

variable {X : Type v} {α : Type u}

/-- A rational indicator. -/
def I (b : Bool) : Rat := if b then 1 else 0

/-- The narrow coverage indicator minus the mean wide coverage indicator. -/
def D (β : α → Rat) (hit wide : X → α → Bool) (i : α) (x : X) : Rat :=
  I (hit x i) - β i * I (wide x i)

variable [DecidableEq α]

/-- Contribution of one plank to the probability of missing a fixed point. -/
def factor (β : α → Rat) (hit wide : α → Bool) (S : List α) (i : α) : Rat :=
  if i ∈ S then 1 - I (hit i) else 1 - β i * I (wide i)

/-- Probability of missing a fixed point in the replacement experiment. -/
def miss (β : α → Rat) (hit wide : α → Bool) (full S : List α) : Rat :=
  (full.map (factor β hit wide S)).prod

/-- Expected number of uncovered points, counted with multiplicity. -/
def Ψ (points : List X) (β : α → Rat) (hit wide : X → α → Bool)
    (full S : List α) : Rat :=
  (points.map fun x => miss β (hit x) (wide x) full S).sum

variable {full S : List α} {i : α}

private theorem prod_erase (w : α → Rat) (hi : i ∈ full) :
    (full.map w).prod = w i * ((full.erase i).map w).prod := by
  induction full with
  | nil => simp at hi
  | cons j xs ih =>
    by_cases h : i = j
    · subst j
      rw [List.erase_cons_head, List.map_cons, List.prod_cons]
    · have him : i ∈ xs := (List.mem_cons.mp hi).resolve_left h
      rw [List.erase_cons_tail (by simpa using Ne.symm h)]
      simp only [List.map_cons, List.prod_cons]
      rw [ih him]
      grind

/-- Pointwise change under one replacement. Only index `i` changes its
factor, and every other factor is the same on the two sides. -/
theorem miss_erase (β : α → Rat) (hit wide : α → Bool)
    (hfull : full.Nodup) (hS : S.Nodup) (hi : i ∈ S) (hi' : i ∈ full) :
    miss β hit wide full (S.erase i) - miss β hit wide full S =
      (I (hit i) - β i * I (wide i)) * miss β hit wide (full.erase i) S := by
  have hrest : (full.erase i).map (factor β hit wide (S.erase i)) =
      (full.erase i).map (factor β hit wide S) := by
    apply List.map_congr_left
    intro j hj
    have hne : j ≠ i := fun e => hfull.not_mem_erase (e ▸ hj)
    simp only [factor, List.mem_erase_of_ne hne]
  unfold miss
  rw [prod_erase (factor β hit wide (S.erase i)) hi',
      prod_erase (factor β hit wide S) hi', hrest]
  have hi0 : i ∉ S.erase i := hS.not_mem_erase
  simp only [factor, hi0, hi, ↓reduceIte]
  grind

/-- Sum of the pointwise changes under one replacement. -/
theorem Ψ_erase (points : List X) (β : α → Rat) (hit wide : X → α → Bool)
    (hfull : full.Nodup) (hS : S.Nodup) (hi : i ∈ S) (hi' : i ∈ full) :
    Ψ points β hit wide full (S.erase i) - Ψ points β hit wide full S =
      (points.map fun x => D β hit wide i x * miss β (hit x) (wide x) (full.erase i) S).sum := by
  unfold Ψ
  induction points with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.sub_self]
  | cons x points ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := miss_erase β (hit x) (wide x) hfull hS hi hi'
    unfold D at *
    grind

/-- Factoring the pointwise product into narrow and wide indices gives
exactly the target used in the sampling estimates. -/
theorem miss_eq_target (β : α → Rat) (hit wide : α → Bool) (full S : List α) :
    miss β hit wide full S =
      target (fun j => decide (j ∈ S)) hit wide β full := by
  unfold miss target missProb
  induction full with
  | nil => simp only [List.map_nil, List.prod_nil, List.filter_nil, List.countP_nil, zeroCount, Rat.one_mul]
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hi : i ∈ S
    · simp only [List.filter_cons, hi, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.countP_cons, factor]
      cases hh : hit i with
      | true =>
        have hz (t : Nat) : zeroCount (t + 1) = 0 := rfl
        simp only [I, ↓reduceIte, hz, Rat.zero_mul, Rat.sub_self]
      | false =>
        simp only [I, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        grind
    · simp only [List.filter_cons, hi, decide_false, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.prod_cons, factor]
      cases hw : wide i <;> simp only [I, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Deletion identity in the form needed for a test evaluated on all
the remaining indices. The retained set is a sublist of the full list. -/
theorem Ψ_erase_target (points : List X) (β : α → Rat) (hit wide : X → α → Bool)
    (hfull : full.Nodup) (hS : S.Sublist full) (hi : i ∈ S) :
    Ψ points β hit wide full (S.erase i) - Ψ points β hit wide full S =
      weighted points (D β hit wide i)
        (fun x => target (fun j => decide (j ∈ S)) (hit x) (wide x) β (full.erase i)) := by
  rw [Ψ_erase points β hit wide hfull (hS.nodup hfull) hi (hS.subset hi)]
  simp only [miss_eq_target, weighted]

/-- The lower bound on a deletion cost transfers directly to the mean test
over all the other coordinates, up to the explicit sampling bias. -/
theorem mean_ge_of_gap (k : Nat) (points : List X) (hit wide : X → α → Bool)
    {β : α → Rat} (hβ : Plank.Variance.Valid β full)
    (hfull : full.Nodup) (hS : S.Sublist full) (hi : i ∈ S) {u : Rat}
    (hgap : 2 ^ (28 * k) * u + (1/2 : Rat)^k *
        (points.map (fun x => (D β hit wide i x).abs)).sum ≤
        Ψ points β hit wide full (S.erase i) - Ψ points β hit wide full S) :
    u ≤ Plank.Variance.expect (retain (fun j => decide (j ∈ S)) β) (full.erase i)
      (Y (28 * k) points (D β hit wide i) (fun j => decide (j ∈ S)) hit wide) := by
  rw [Ψ_erase_target points β hit wide hfull hS hi] at hgap
  exact Y_mean_ge k _ _ _ _ _ _ (fun j hj => hβ j (List.mem_of_mem_erase hj)) hgap

/-- With all planks replaced, the miss probability at a point depends only on
the widened planks that contain it. -/
theorem miss_empty (β : α → Rat) (hit wide : α → Bool) (full : List α) :
    miss β hit wide full [] = missProb β full wide := by
  unfold miss missProb
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : wide i <;> simp [factor, I, h] <;> grind

/-- With equal retention probabilities, each covering wide plank contributes
one factor of `1 - b`. -/
theorem miss_empty_eq_pow (b : Rat) (hit wide : α → Bool) (full : List α) :
    miss (fun _ => b) hit wide full [] = (1 - b) ^ (full.countP wide) := by
  rw [miss_empty]
  unfold missProb
  induction full with
  | nil => simp only [List.map_nil, List.prod_nil, List.countP_nil, Rat.pow_zero]
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
    cases hi : wide i with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Rat.one_mul]
    | true => simp only [↓reduceIte, Rat.pow_succ]; grind

/-- The all-replaced endpoint of the comparison. -/
theorem Ψ_empty (points : List X) (b : Rat) (hit wide : X → α → Bool) (full : List α) :
    Ψ points (fun _ => b) hit wide full [] =
      (points.map fun x => (1 - b) ^ (full.countP (wide x))).sum := by
  simp only [Ψ, miss_empty_eq_pow]

/-- All planks are present at the other endpoint. -/
theorem miss_full (β : α → Rat) (hit wide : α → Bool) (full : List α) :
    miss β hit wide full full = zeroCount (full.countP hit) := by
  rw [miss_eq_target]
  unfold target
  have hn : full.filter (fun j => decide (j ∈ full)) = full :=
    List.filter_eq_self.mpr (fun _ hj => decide_eq_true hj)
  have hw : full.filter (fun j => !(decide (j ∈ full))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    simp [hj]
  rw [hn, hw]
  simp only [missProb, List.map_nil, List.prod_nil, Rat.mul_one]

/-- Before any replacements the sum counts exactly the uncovered points. -/
theorem Ψ_full (points : List X) (β : α → Rat) (hit wide : X → α → Bool) (full : List α) :
    Ψ points β hit wide full full =
      (points.map fun x => zeroCount (full.countP (hit x))).sum := by
  simp only [Ψ, miss_full]

/-- A covering leaves no uncovered point before replacement. -/
theorem Ψ_full_eq_zero (points : List X) (β : α → Rat) (hit wide : X → α → Bool)
    (full : List α) (hcover : ∀ x ∈ points, ∃ i ∈ full, hit x i = true) :
    Ψ points β hit wide full full = 0 := by
  rw [Ψ_full]
  induction points with
  | nil => rfl
  | cons x pts ih =>
    have hx : 0 < full.countP (hit x) := List.countP_pos_iff.mpr (hcover x List.mem_cons_self)
    have hz : zeroCount (full.countP (hit x)) = 0 := by
      cases hh : full.countP (hit x) with
      | zero => omega
      | succ n => rfl
    rw [List.map_cons, List.sum_cons, hz, Rat.zero_add]
    exact ih (fun y hy => hcover y (List.mem_cons_of_mem x hy))

/-- Every pointwise miss probability belongs to the unit interval. -/
theorem miss_valid {β : α → Rat} (hβ : Plank.Variance.Valid β full)
    (hit wide : α → Bool) (S : List α) :
    0 ≤ miss β hit wide full S ∧ miss β hit wide full S ≤ 1 := by
  rw [miss_eq_target]
  unfold target
  have hv := missProb_valid (β := β)
    (xs := full.filter (fun j => !(decide (j ∈ S))))
    (fun j hj => hβ j (List.mem_filter.mp hj).1) wide
  cases (full.filter (fun j => decide (j ∈ S))).countP hit with
  | zero => rw [zeroCount, Rat.one_mul]; exact hv
  | succ n => rw [zeroCount, Rat.zero_mul]; grind

/-- The loss from a single change is bounded by the absolute mass of its
coefficient. This estimate is uniform in the current list of survivors. -/
theorem Ψ_erase_le (points : List X) (hit wide : X → α → Bool)
    {β : α → Rat} (hβ : Plank.Variance.Valid β full)
    (hfull : full.Nodup) (hS : S.Sublist full) (hi : i ∈ S) :
    Ψ points β hit wide full (S.erase i) - Ψ points β hit wide full S ≤
      (points.map (fun x => (D β hit wide i x).abs)).sum := by
  rw [Ψ_erase points β hit wide hfull (hS.nodup hfull) hi (hS.subset hi)]
  have hβ' : Plank.Variance.Valid β (full.erase i) :=
    fun j hj => hβ j (List.mem_of_mem_erase hj)
  induction points with
  | nil => exact Rat.le_refl
  | cons x points ih =>
    obtain ⟨hm0, hm1⟩ := miss_valid hβ' (hit x) (wide x) S
    have hd : D β hit wide i x ≤ (D β hit wide i x).abs := by
      rcases Rat.le_total (a := 0) (b := D β hit wide i x) with h | h
      · rw [Rat.abs_of_nonneg h]; exact Rat.le_refl
      · rw [Rat.abs_of_nonpos h]; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hd hm0
    have h2 := Rat.mul_le_mul_of_nonneg_left hm1 (Rat.abs_nonneg (x := D β hit wide i x))
    simp only [List.map_cons, List.sum_cons]
    grind

end Plank.Replacement
