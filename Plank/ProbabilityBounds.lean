module
public import Plank.Numeric
public import Plank.Rows
import all Plank.Entropy
import all Plank.Rows

/-!
# Counting the exceptional draws

Put T = 2^(4096(s+2)), so that n = T^512. We use the numerical
slack twice. The witnesses cost at most a 1/(2T) fraction of the
draws, and the mean pair cost is at most 1/(2T) of its threshold.
-/

@[expose] public section
namespace Plank
open UnionBound
set_option exponentiation.threshold 2048

/-- Keep the full exponential saving from the binomial sum. -/
theorem witnessCost_many (n gridSize minTests A B M L : Nat) (hM : 0 < M)
    (hn : n ≤ M * minTests) (hL : 1 + 2*n*gridSize ≤ L^10)
    (hAB : 8*M*L*A ≤ B) :
    2^minTests * witnessCost n gridSize minTests A B ≤ B^n := by
  have hp : 0 < 2^minTests * (2*M)^n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.mul_pos (by decide) hM))
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (2*M)^n * 4^minTests * witnessCost n gridSize minTests A B := by
      rw [show (4:Nat)^minTests = 2^minTests * 2^minTests from Nat.mul_pow 2 2 minTests]
      ac_rfl
    _ ≤ (2*M+1)^n * B^n := by
      rw [← binomial_sum n (2*M)]
      unfold witnessCost
      apply scaled_sum (xs := testLengths n minTests) List.filter_sublist
      intro ℓ hℓ
      obtain ⟨hmin, hmax⟩ := mem_testLengths.mp hℓ
      exact scaled_term hL hAB hmin hmax
    _ ≤ _ := Nat.mul_le_mul_right _ (Growth.growth hM hn)

namespace Scale

theorem counting_many (s size : Nat) :
    2 * T s * witnessCost (n s) (n s + n s + 1) (params s size).minTests 1 (B s)
      ≤ B s ^ n s := by
  have hmin : (k s).succ ≤ (params s size).minTests :=
    Nat.le_trans (show (k s).succ ≤ T s from Nat.lt_two_pow_self)
      (Nat.le_self_pow (by decide : (508:Nat) ≠ 0) (T s))
  have hfactor : 2 * T s ≤ 2 ^ (params s size).minTests := by
    rw [Nat.mul_comm, show T s * 2 = 2^(k s).succ from (Nat.pow_succ 2 (k s)).symm]
    exact Nat.pow_le_pow_right (by decide) hmin
  apply Nat.le_trans (Nat.mul_le_mul_right _ hfactor)
  apply witnessCost_many _ _ _ _ _ ((T s)^4) ((T s)^104)
    (Nat.pow_pos (T_pos s)) _ (alpha_bound s) (single_bound s)
  dsimp only [params,n]
  rw [← Nat.pow_add]
  exact Nat.le_refl _

end Scale

namespace Rows
open Scale Shells

/-- The row sum costs at most T^226. The pair threshold is T^300. -/
theorem cost_budget_many (s : Nat) (u : Point) (hu : u ∈ grid (n s)) :
    2 * (n s:Rat) * (n s:Rat) * ((grid (n s)).map (cost s u)).sum ≤
      (T s:Rat)^299 * ((grid (n s)).length : Rat) := by
  have hrow := row_bound hu (Rat.pow_nonneg (n:=224) (Rat.natCast_nonneg (a:=T s)))
  have ht : (2:Rat) ≤ (T s : Rat) := by
    have h := T_large s
    exact Rat.natCast_le_natCast.mpr (show 2 ≤ T s by omega)
  have hstep : 2 * ((T s:Rat)^224 * (T s:Rat)^2) ≤ (T s:Rat)^299 := by
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ht (Rat.mul_nonneg
      (Rat.pow_nonneg (n:=224) (Rat.natCast_nonneg (a:=T s)))
      (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=T s)))))
    rw [← Lean.Grind.Semiring.pow_add, Rat.mul_comm, ← Rat.pow_succ]
    exact pow_mono (by decide)
  have hh := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrow (show (0:Rat) ≤ 2 by grind)) hstep
  rw [grid_length, Rat.natCast_mul]
  have h := Rat.mul_le_mul_of_nonneg_right hh
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n s)) (Rat.natCast_nonneg (a:=n s)))
  rw [Rat.mul_comm _ ((n s:Rat) * (n s:Rat)), Rat.mul_comm (2:Rat) _] at h
  unfold cost
  calc
    _ = (n s:Rat) * (n s:Rat) *
      (((grid (n s)).map (fun v => (T s:Rat)^224 / dist u v ^ 2)).sum * 2) := by grind
    _ ≤ _ := h

end Rows
end Plank
