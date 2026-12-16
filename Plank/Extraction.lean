module
public import Plank.Deletion
public import Plank.GoodSample

/-!
# From a comparison gap to one sample and many passing tests

The hypotheses below are local to the input lists and the individual tests.
In particular, there is no assumption that a common successful sample exists.
The list A contains the sample of both types. Its order is inherited from full.
-/

public section

namespace Plank.Extraction

open Plank.Variance Plank.GoodSample

variable {ι : Type u} [DecidableEq ι]

/-- Inputs for a fixed list S. The test for i is evaluated with i omitted.
The error δ is in units of the original cost Ψ, so the bias inequality
compares a deletion cost with the test mean multiplied by r. The last field
bounds the expected sample size plus the sum of the Chebyshev bounds. -/
structure Estimates (Ψ : List ι → Rat) (full S : List ι) (r δ t : Rat)
    (p : ι → Rat) (f : ι → List ι → Rat) (c : ι → ι → Rat) : Prop where
  valid : Valid p full
  bias : ∀ i ∈ S, Ψ (S.erase i) - Ψ S ≤ r * expect p (full.erase i) (f i) + δ
  bounded : ∀ i ∈ S, Bounded (full.erase i) (c i) (f i)
  budget : (full.map p).sum +
    (S.map fun i => ((full.erase i).map fun j => c i j ^ 2).sum / t ^ 2).sum
      ≤ (S.length : Rat) / 11

/-- Greedy deletion followed by averaging and the omitted-index lower-tail
bound. Only lists above the guaranteed size threshold need estimates. Neither
the test functions nor the retention probabilities need to be the same for
different lists S. The last inequality is a size bound on U with no division
or rounding. -/
theorem extract (Ψ : List ι → Rat) {full : List ι} (hn : full.Nodup)
    {gap K τ r δ a t : Rat}
    {p : List ι → ι → Rat} {f : List ι → ι → List ι → Rat}
    {c : List ι → ι → ι → Rat}
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hr : 0 < r) (ht : 0 < t)
    (hgap : gap < Ψ [] - Ψ full)
    (hstep : ∀ T : List ι, T.Sublist full → ∀ i ∈ T, Ψ (T.erase i) - Ψ T ≤ K)
    (hmargin : r * (a + t) + δ ≤ τ)
    (hest : ∀ S : List ι, S.Sublist full →
      gap - (full.length : Rat) * τ < K * (S.length : Rat) →
      Estimates Ψ full S r δ t (p S) (f S) (c S)) :
    ∃ S A U : List ι,
      S.Sublist full ∧ S.Nodup ∧
      gap - (full.length : Rat) * τ < Ψ [] - Ψ S ∧
      gap - (full.length : Rat) * τ < K * (S.length : Rat) ∧
      (∀ i ∈ S, τ ≤ Ψ (S.erase i) - Ψ S) ∧
      Good full S (fun B i => decide (f S i B < a)) A U ∧
      (∀ i ∈ U, a ≤ f S i A) ∧
      10 * (gap - (full.length : Rat) * τ) < 11 * K * (U.length : Rat) := by
  obtain ⟨S, hs, hnd, hleft, hsize, hstop⟩ :=
    Deletion.exists_large_sublist Ψ hn hτ hstep hgap
  have est := hest S hs hsize
  have hmean (i : ι) (hi : i ∈ S) :
      a + t ≤ expect (p S) (full.erase i) (f S i) := by
    apply Rat.le_of_mul_le_mul_left _ hr
    have hb := est.bias i hi
    have hd := hstop i hi
    grind
  obtain ⟨A, U, good, hpass⟩ := exists_sample_of_bounded_differences
    est.valid hn hs ht est.bounded hmean est.budget
  refine ⟨S, A, U, hs, hnd, hleft, hsize, hstop, good, hpass, ?_⟩
  have hmany := Rat.natCast_le_natCast.mpr good.many
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at hmany
  have hu := Rat.mul_le_mul_of_nonneg_left hmany hK
  grind

end Plank.Extraction
