module
public import Plank.Omit

/-!
# One small sample works for many indices

The sample may contain indices outside the set S under consideration. We pay
for every sampled index and for each unsampled member of S that fails its test.
The resulting cost counts every lost member of S at least once.
-/

@[expose] public section

namespace Plank.GoodSample

open Plank.Variance

variable {ι : Type u} {p : ι → Rat} {full S : List ι}

/-- One of the sublists has cost at most the expectation. At each decision
we choose the branch with smaller conditional mean. -/
theorem exists_le_expect (hp : Valid p full) (cost : List ι → Rat) :
    ∃ A : List ι, A.Sublist full ∧ cost A ≤ expect p full cost := by
  induction full generalizing cost with
  | nil => exact ⟨[], .refl _, Rat.le_refl⟩
  | cons i xs ih =>
    obtain ⟨h0, h1⟩ := hp i List.mem_cons_self
    rcases Rat.le_total (a := expect p xs (fun A => cost (i :: A)))
      (b := expect p xs cost) with h | h
    · obtain ⟨A, hA, he⟩ := ih hp.tail (fun A => cost (i :: A))
      have hw := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - p i by grind)
      refine ⟨i :: A, hA.cons_cons i, ?_⟩
      rw [expect]
      grind
    · obtain ⟨A, hA, he⟩ := ih hp.tail cost
      have hw := Rat.mul_le_mul_of_nonneg_left h h0
      refine ⟨A, hA.cons i, ?_⟩
      rw [expect]
      grind

variable [DecidableEq ι]

/-- The failed tests among unsampled indices of S. -/
def failures (S : List ι) (bad : List ι → ι → Bool) (A : List ι) : List ι :=
  S.filter fun i => decide (i ∉ A ∧ bad A i = true)

/-- Total cost in the averaging step, counted in indices. -/
def cost (S : List ι) (bad : List ι → ι → Bool) (A : List ι) : Nat :=
  A.length + (failures S bad A).length

/-- The sample A and the indices U certified by it. -/
structure Good (full S : List ι) (bad : List ι → ι → Bool) (A U : List ι) : Prop where
  sample : A.Sublist full
  sample_nodup : A.Nodup
  tested : U.Sublist S
  tested_nodup : U.Nodup
  disjoint : ∀ i ∈ U, i ∉ A
  passes : ∀ i ∈ U, bad A i = false
  many : 10 * S.length ≤ 11 * U.length
  small : 10 * A.length ≤ U.length

/-- Linearity of expectation requires no independence between the tests. -/
theorem expect_failures (p : ι → Rat) (full S : List ι) (bad : List ι → ι → Bool) :
    expect p full (fun A => ((failures S bad A).length : Rat)) =
      (S.map fun i => prob p full (fun A => i ∉ A ∧ bad A i = true)).sum := by
  induction S with
  | nil =>
    simpa [failures] using expect_scale p full (fun _ => (0 : Rat)) 0
  | cons i S ih =>
    have heq : (fun A => ((failures (i :: S) bad A).length : Rat)) =
        (fun A => (if i ∉ A ∧ bad A i = true then (1 : Rat) else 0) +
          ((failures S bad A).length : Rat)) := by
      funext A
      by_cases h : i ∉ A ∧ bad A i = true <;>
        simp [failures, h, Rat.natCast_add, Rat.add_comm, Rat.zero_add]
    rw [heq, expect_add, ih, List.map_cons, List.sum_cons]
    rfl

/-- The expected cost is the expected sample size plus a sum of individual
probabilities. The event for i already includes its omission from the sample. -/
theorem expect_cost (p : ι → Rat) (full S : List ι) (bad : List ι → ι → Bool) :
    expect p full (fun A => (cost S bad A : Rat)) =
      expect p full (fun A => (A.length : Rat)) +
        (S.map fun i => prob p full (fun A => i ∉ A ∧ bad A i = true)).sum := by
  simp only [cost, Rat.natCast_add]
  rw [expect_add, expect_failures]

/-- A deterministic sample with low cost certifies many other indices. -/
theorem good_of_cost (hn : full.Nodup) (hs : S.Sublist full)
    {bad : List ι → ι → Bool} {A : List ι} (ha : A.Sublist full)
    (hc : 11 * cost S bad A ≤ S.length) :
    ∃ U : List ι, Good full S bad A U := by
  let U := S.filter fun i => decide (i ∉ A ∧ bad A i = false)
  have hu : U.Sublist S := List.filter_sublist
  have hp : ∀ i ∈ U, i ∉ A ∧ bad A i = false := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hcov : S ⊆ A ++ failures S bad A ++ U := by
    intro i hi
    by_cases hin : i ∈ A
    · simp [hin]
    · cases hb : bad A i <;> simp [U, failures, hi, hin, hb]
  have hlen := (hs.nodup hn).length_le_of_subset hcov
  rw [List.length_append, List.length_append] at hlen
  unfold cost at hc
  exact ⟨U, ha, ha.nodup hn, hu, hu.nodup (hs.nodup hn),
    fun i hi => (hp i hi).1, fun i hi => (hp i hi).2, by omega, by omega⟩

/-- A small expected cost yields one sample passing all the required tests. -/
theorem exists_good_sample (hp : Valid p full) (hn : full.Nodup) (hs : S.Sublist full)
    {bad : List ι → ι → Bool}
    (hmean : expect p full (fun A => (cost S bad A : Rat)) ≤ (S.length : Rat) / 11) :
    ∃ A U : List ι, Good full S bad A U := by
  obtain ⟨A, ha, he⟩ := exists_le_expect hp (fun A => (cost S bad A : Rat))
  refine ⟨A, good_of_cost hn hs ha ?_⟩
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_ofNat]
  have h := Rat.le_trans he hmean
  grind


/-- Sum any bounds on the individual omission-and-failure probabilities. -/
theorem expect_cost_le {bad : List ι → ι → Bool} {bound : ι → Rat}
    (h : ∀ i ∈ S, prob p full (fun A => i ∉ A ∧ bad A i = true) ≤ bound i) :
    expect p full (fun A => (cost S bad A : Rat)) ≤
      (full.map p).sum + (S.map bound).sum := by
  rw [expect_cost, Omit.expect_length]
  induction S with
  | nil => exact Rat.le_refl
  | cons i S ih =>
    have hhead := h i List.mem_cons_self
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- A simultaneous conclusion from the bounded-differences estimates. For each
i, the mean and the coordinate oscillations refer only to the experiment with
i omitted. The single resulting sample need not be independent of the tests. -/
theorem exists_sample_of_bounded_differences (hp : Valid p full) (hn : full.Nodup)
    (hs : S.Sublist full) {f : ι → List ι → Rat} {c : ι → ι → Rat}
    {a t : Rat} (ht : 0 < t)
    (hbound : ∀ i ∈ S, Bounded (full.erase i) (c i) (f i))
    (hmean : ∀ i ∈ S, a + t ≤ expect p (full.erase i) (f i))
    (hbudget : (full.map p).sum +
      (S.map fun i => ((full.erase i).map fun j => c i j ^ 2).sum / t ^ 2).sum
        ≤ (S.length : Rat) / 11) :
    ∃ A U : List ι, Good full S (fun B i => decide (f i B < a)) A U ∧
      ∀ i ∈ U, a ≤ f i A := by
  let bad := fun B i => decide (f i B < a)
  have htest (i : ι) (hi : i ∈ S) :
      prob p full (fun A => i ∉ A ∧ bad A i = true) ≤
        ((full.erase i).map fun j => c i j ^ 2).sum / t ^ 2 := by
    simpa only [bad, prob, decide_eq_true_eq] using
      Omit.prob_omit_lt_le hp hn (hs.subset hi) (hbound i hi) ht (hmean i hi)
  obtain ⟨A, U, hg⟩ := exists_good_sample hp hn hs
    (Rat.le_trans (expect_cost_le htest) hbudget)
  refine ⟨A, U, hg, ?_⟩
  intro i hi
  have he := hg.passes i hi
  exact Std.not_lt.mp (of_decide_eq_false he)

end Plank.GoodSample
