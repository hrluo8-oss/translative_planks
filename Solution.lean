module
public import Plank.SphereSample
public import Plank.VolumeRatio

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

open Plank Plank.Annulus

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
  obtain ⟨A,M₀,_,_,density⟩ := full_count d hd
  obtain ⟨K,n₀,hK,h₀,step⟩ := Atlas.sizes (max (8*d*d*d*d) (A*4))
  have hd' : 0 < d := by omega
  have hK' : 0 < 8*d*d*d*d*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) hd') hd') hd') hd') hK
  refine ⟨8*d*d*d*d*K,n₀,hK',h₀,?_⟩
  intro n hn
  have hn' := Nat.le_trans h₀ hn
  obtain ⟨s,hs,lo,num⟩ := step n hn
  apply volume_ratio hd hn' (success d n (8*d*d*d*d*K)) (fun _ h => h.1)
    (max M₀ (Scale.n s))
  intro M hm
  exact sphere_sample hd (by omega) hK (Nat.le_trans (Nat.le_max_left _ _) hs)
    (Nat.le_trans (Nat.le_max_right _ _) hs) lo num
    (Nat.le_trans (Nat.le_max_right _ _) hm)
    (density M (Nat.le_trans (Nat.le_max_left _ _) hm))
