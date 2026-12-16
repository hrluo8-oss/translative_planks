module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Random directions and the translative plank conjecture

Choose n points independently and uniformly in the open annulus with
radii 1/2 and 1. Their directions are uniform on the entire sphere.
Each yᵢ represents its direction without normalization. A plank of
half-width r is given by |⟨yᵢ,x⟩ − aᵢ| ≤ r ‖yᵢ‖. As aᵢ runs through the
reals this gives every translate. The strict reverse inequality below
is squared to eliminate square roots.

The probability bound uses inner volume. At mesh M each index z names
a half-open cube of side 1/M in dimension dn. Distinct indices give
disjoint cubes. The supremum counts only cubes wholly contained in S.
-/

/-- Independent random plank directions fail to cover the closed unit ball
with probability at least 1 − 1/n², simultaneously for all translations.
The probability is expressed as relative inner volume on a product of
annuli. The full width is twice the quantity r. -/
public theorem random_planks_no_translative_cover (d : ℕ) (hd : 3 ≤ d) :
    ∃ K n₀ : ℕ, 0 < K ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      let r := (n.log2 : ℝ) / ((K : ℝ) * n)
      let Ω : Set (Fin n → Fin d → ℝ) :=
        {y | ∀ i, 1/4 < (∑ j, y i j * y i j) ∧ (∑ j, y i j * y i j) < 1}
      let good : Set (Fin n → Fin d → ℝ) :=
        {y | y ∈ Ω ∧ ∀ a : Fin n → ℝ, ∃ x : Fin d → ℝ,
          (∑ j, x j * x j) ≤ 1 ∧ ∀ i,
            r^2 * (∑ j, y i j * y i j) < ((∑ j, y i j * x j) - a i)^2}
      let vol := fun S : Set (Fin n → Fin d → ℝ) =>
        sSup {b : ℝ | ∃ (M : ℕ) (L : List (Fin n → Fin d → ℤ)),
          0 < M ∧ L.Nodup ∧
          (∀ z ∈ L, ∀ y : Fin n → Fin d → ℝ,
            (∀ i j, (z i j : ℝ) ≤ M * y i j ∧ (M : ℝ) * y i j < (z i j : ℝ) + 1) →
            y ∈ S) ∧ b = (L.length : ℝ) / (M : ℝ)^(d*n)}
      0 < vol Ω ∧ 1 - 1 / (n : ℝ)^2 ≤ vol good / vol Ω := by
  sorry
