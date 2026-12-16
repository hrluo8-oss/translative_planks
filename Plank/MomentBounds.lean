module
public import Plank.ProbabilityBounds

/-!
# Bounds for the sixteenth moment

The witness count saves a factor of at least 2n². For the pair cost,
an edge with a fresh endpoint is controlled by a row average. An edge
whose endpoints have both appeared has at most 32² choices, each of
cost at most T^224. Together these contributions cost at most T^227
per step. Sixteen steps suffice for the same factor of 2n².
-/

@[expose] public section
namespace Plank
set_option exponentiation.threshold 8192

namespace Scale

theorem counting_strong (s size : Nat) :
    2 * (n s)^2 * witnessCost (n s) (n s + n s + 1) (params s size).minTests 1 (B s)
      ≤ B s ^ n s := by
  have hsmall : k s * (512 * 2) + 1 ≤ (T s)^2 := by
    have hk : k s ≤ T s := T_ge s
    have ht := T_large s
    have hmul := Nat.mul_le_mul_right (T s) (show 1025 ≤ T s by omega)
    rw [Nat.pow_two]
    omega
  have hfactor : 2 * (n s)^2 ≤ 2 ^ (params s size).minTests := by
    rw [Nat.mul_comm, n, T, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans hsmall (Nat.pow_le_pow_right (T_pos s) (by decide : 2 ≤ 508)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hfactor)
  apply witnessCost_many _ _ _ _ _ ((T s)^4) ((T s)^104)
    (Nat.pow_pos (T_pos s)) _ (alpha_bound s) (single_bound s)
  dsimp only [params,n]
  rw [← Nat.pow_add]
  exact Nat.le_refl _

end Scale

namespace Rows
open Scale Shells

/-- Bound on the mean cost of one row. -/
def p (s : Nat) : Rat := (T s:Rat)^226 / ((n s:Rat) * (n s:Rat))

theorem strong_p_nonneg (s : Nat) : 0 ≤ p s := by
  have hn := Rat.natCast_pos.mpr (n_pos s)
  exact Rat.le_of_lt (div_pos (Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s))) (Rat.mul_pos hn hn))

theorem cost_symm (s : Nat) (u v : Point) : cost s u v = cost s v u := by
  have h : radius u v = radius v u := by
    unfold radius axisDist
    omega
  unfold cost dist
  rw [h]

theorem cost_upper (s : Nat) (u v : Point) : cost s u v ≤ (T s:Rat)^224 := by
  have hd : 1 ≤ dist u v := by
    unfold dist
    split
    · exact Rat.le_refl
    · exact Rat.natCast_le_natCast.mpr (show 1 ≤ radius u v by omega)
  have hd2 : 1 ≤ dist u v ^ 2 := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact Rat.le_trans hd (by
      have h := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt (dist_pos u v))
      rwa [Rat.one_mul] at h)
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 2) (dist_pos u v))
  rw [cost, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (dist_pos u v)))]
  have h := Rat.mul_le_mul_of_nonneg_left hd2
    (Rat.pow_nonneg (n := 224) (Rat.natCast_nonneg (a := T s)))
  rwa [Rat.mul_one] at h

private theorem p_cancel (s : Nat) : p s * ((n s:Rat) * (n s:Rat)) = (T s:Rat)^226 := by
  have hn := Rat.natCast_pos.mpr (n_pos s)
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hn hn))

theorem strong_row (s : Nat) (u : Point) (hu : u ∈ grid (n s)) :
    ((grid (n s)).map (cost s u)).sum ≤ p s * (grid (n s)).length := by
  rw [grid_length, Rat.natCast_mul, p_cancel]
  have h := row_bound hu (Rat.pow_nonneg (n := 224) (Rat.natCast_nonneg (a := T s)))
  rw [← Lean.Grind.Semiring.pow_add] at h
  exact h

theorem strong_budget (s : Nat) :
    (n s:Rat) * ((n s:Rat) * p s) + 32 * (32 * (T s:Rat)^224) ≤ (T s:Rat)^227 := by
  rw [← Rat.mul_assoc, Rat.mul_comm _ (p s), p_cancel]
  have hb : (T s)^226 + 32 * (32 * (T s)^224) ≤ (T s)^227 := by
    have ht := T_large s
    have h := Nat.mul_le_mul_left ((T s)^226) (show 1025 ≤ T s by omega)
    have he := Nat.pow_le_pow_right (T_pos s) (show 224 ≤ 226 by decide)
    rw [show (T s)^227 = (T s)^226 * T s from Nat.pow_succ (T s) 226]
    omega
  have h := Rat.natCast_le_natCast.mpr hb
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at h
  exact h

theorem tail_budget (s : Nat) :
    (2:Rat) * (n s:Rat)^2 * ((T s:Rat)^227)^16 ≤ ((T s:Rat)^300)^16 := by
  have hb : 2 * (n s)^2 * ((T s)^227)^16 ≤ ((T s)^300)^16 := by
    have ht := T_large s
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (show 2 ≤ T s by omega)))
    rw [n, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (T s),
      ← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (T_pos s) (by decide)
  have h := Rat.natCast_le_natCast.mpr hb
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at h
  exact h

end Rows
end Plank
