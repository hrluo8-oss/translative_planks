module

public import Std

/-!
# Absorbing the slack in the finite witness count

The factor (1 + 1/(2M))^n costs at most one factor of two per block of M
coordinates. All estimates are in natural numbers, without division.
-/

@[expose] public section

namespace Plank.Growth

/-- The denominator-cleared form of Bernoulli's inequality at −1/(D+1). -/
theorem bernoulli (D k : Nat) (hk : k ≤ D) :
    (D+1)^k * (D+1-k) ≤ D^k * (D+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (D+1) * (D-k) ≤ D * (D+1-k) := by
      have heq : D+1-k = D-k+1 := by omega
      rw [heq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, show D+1-(k+1) = D-k by omega, Nat.mul_assoc]
    calc
      _ ≤ (D+1)^k * (D * (D+1-k)) := Nat.mul_le_mul_left _ hstep
      _ = D * ((D+1)^k * (D+1-k)) := Nat.mul_left_comm _ _ _
      _ ≤ D * (D^k * (D+1)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm D]

/-- A full block contributes at most a factor of two. -/
theorem block (M : Nat) : (2*M+1)^M ≤ 2 * (2*M)^M := by
  have hb := bernoulli (2*M) M (by omega)
  have hd : 2*M+1 ≤ 2 * (2*M+1-M) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*M+1-M by omega)
  rw [Nat.mul_comm 2 ((2*M)^M), Nat.mul_assoc ((2*M)^M)]
  exact Nat.le_trans hb (Nat.mul_le_mul_left _ hd)

/-- Pad n to a whole number of blocks, then cancel the padding. -/
theorem growth {M n minTests : Nat} (hM : 0 < M) (hn : n ≤ M * minTests) :
    (2*M+1)^n ≤ 2^minTests * (2*M)^n := by
  have hblocks := Nat.pow_le_pow_left (block M) minTests
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hblocks
  let r := M * minTests - n
  have hpad : n + r = M * minTests := Nat.add_sub_of_le hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) (show 0 < 2*M by omega))
  calc
    _ ≤ (2*M+1)^n * (2*M+1)^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (2*M)) _)
    _ = (2*M+1)^(M * minTests) := by rw [← Nat.pow_add, hpad]
    _ ≤ 2^minTests * (2*M)^(M * minTests) := hblocks
    _ = _ := by rw [Nat.mul_assoc (2^minTests), ← Nat.pow_add, hpad]

end Plank.Growth
