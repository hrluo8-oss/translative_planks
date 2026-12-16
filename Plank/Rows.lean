module
public import Plank.Harmonic
public import Plank.Scales

/-!
# Summing the pair estimates

The diagonal is assigned distance one. A common row estimate then handles
both the squared overlap and the signed correlation, including repetitions
of a direction in a product draw.
-/
@[expose] public section
namespace Plank.Rows

open Plank.Shells Plank.Scale
set_option exponentiation.threshold 2048

def dist (u v : Point) : Rat :=
  if radius u v = 0 then 1 else (radius u v : Rat)

theorem dist_pos (u v : Point) : 0 < dist u v := by
  unfold dist
  split
  · grind
  · exact Rat.natCast_pos.mpr (by omega)

theorem dist_self (u : Point) : dist u u = 1 := by simp [dist, radius_zero]

theorem dist_of_pos {u v : Point} (h : 0 < radius u v) :
    dist u v = (radius u v : Rat) := by
  simp [dist,Nat.ne_of_gt h]

def cost (s : Nat) (u v : Point) : Rat :=
  (T s : Rat)^224 / dist u v ^ 2

def corr (s : Nat) (u v : Point) : Rat :=
  (1 / (T s : Rat)^488) / dist u v ^ 2

theorem div_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

theorem cost_pos (s : Nat) (u v : Point) : 0 < cost s u v :=
  div_pos (Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s))) (Rat.pow_pos (dist_pos u v))

theorem corr_pos (s : Nat) (u v : Point) : 0 < corr s u v :=
  div_pos (div_pos (by grind) (Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s))))
    (Rat.pow_pos (dist_pos u v))

private theorem log_factor_nat (s : Nat) : 1 + 8*((n s).log2+1) ≤ T s ^ 2 := by
  have hlog : (n s).log2 = k s * 512 := by
    rw [n, T, ← Nat.pow_mul, Nat.log2_two_pow]
  have hk : k s ≤ T s := T_ge s
  have hl := T_large s
  have hh := Nat.mul_le_mul_right (T s) (show 4105 ≤ T s by omega)
  rw [hlog, Nat.pow_two]
  omega

theorem log_factor (s : Nat) : (1:Rat) + 8*(((n s).log2:Rat)+1) ≤ (T s:Rat)^2 := by
  have h := Rat.natCast_le_natCast.mpr (log_factor_nat s)
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at h
  exact h

/-- Absorb the logarithmic loss uniformly over centers of the grid. -/
theorem row_bound {s : Nat} {u : Point} (hu : u ∈ grid (n s)) {W : Rat} (hw : 0 ≤ W) :
    ((grid (n s)).map (fun v => W / dist u v ^ 2)).sum ≤ W * (T s:Rat)^2 := by
  have h := Harmonic.sum_le hu (fun v => W / dist u v ^ 2) (f0 := W) hw
    (by rw [dist_self]; grind)
    (by intro v _ h; rw [dist_of_pos h]; exact Rat.le_refl)
  apply Rat.le_trans h
  calc
    _ = W * (1 + 8*(((n s).log2:Rat)+1)) := by grind
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_left (log_factor s) hw

private theorem pow_mono {s i j : Nat} (h : i ≤ j) :
    (T s:Rat)^i ≤ (T s:Rat)^j := by
  rw [← Rat.natCast_pow, ← Rat.natCast_pow]
  exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (T_pos s) h)

private theorem le_step (s : Nat) : 2 * ((T s:Rat)^224 * (T s:Rat)^2) ≤ (T s:Rat)^300 := by
  have h : (2:Rat) ≤ (T s : Rat) := by
    have h := T_large s
    exact Rat.natCast_le_natCast.mpr (show 2 ≤ T s by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg
    (Rat.pow_nonneg (n:=224) (Rat.natCast_nonneg (a:=T s)))
    (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=T s))))
  apply Rat.le_trans hmul
  rw [← Lean.Grind.Semiring.pow_add, Rat.mul_comm, ← Rat.pow_succ]
  exact pow_mono (by decide)

/-- The product draw violates the pair budget with probability at most one half. -/
theorem cost_budget (s : Nat) (u : Point) (hu : u ∈ grid (n s)) :
    2 * (n s:Rat) * (n s:Rat) * ((grid (n s)).map (cost s u)).sum ≤
      (T s:Rat)^300 * ((grid (n s)).length : Rat) := by
  have hrow := row_bound hu (Rat.pow_nonneg (n:=224) (Rat.natCast_nonneg (a:=T s)))
  have hh := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrow (show (0:Rat) ≤ 2 by grind)) (le_step s)
  rw [grid_length, Rat.natCast_mul]
  have h := Rat.mul_le_mul_of_nonneg_right hh
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n s)) (Rat.natCast_nonneg (a:=n s)))
  rw [Rat.mul_comm _ ((n s:Rat) * (n s:Rat)), Rat.mul_comm (2:Rat) _] at h
  unfold cost
  calc
    _ = (n s:Rat) * (n s:Rat) *
      (((grid (n s)).map (fun v => (T s:Rat)^224 / dist u v ^ 2)).sum * 2) := by grind
    _ ≤ _ := h

private theorem clear_corr {a b c d : Rat} (ha : 0 < a) (hb : 0 < b)
    (h : c * b ≤ d * a) : 1/a * c ≤ d * (1/b) := by
  apply Rat.le_of_mul_le_mul_right _ ha
  apply Rat.le_of_mul_le_mul_right _ hb
  calc
    _ = c * (1/a * a) * b := by grind
    _ = c * b := by rw [Rat.div_mul_cancel (Rat.ne_of_gt ha), Rat.mul_one]
    _ ≤ d * a := h
    _ = (d * a) * (1/b * b) := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.mul_one]
    _ = _ := by grind

/-- Uniform row bound used in the one-direction estimate. -/
theorem corr_budget (s : Nat) (u : Point) (hu : u ∈ grid (n s)) :
    ((grid (n s)).map (corr s u)).sum ≤ ((grid (n s)).length : Rat) * (1 / (T s:Rat)^1320) := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hw : 0 < 1 / (T s:Rat)^488 := div_pos (by grind) (Rat.pow_pos ht)
  apply Rat.le_trans (row_bound hu (Rat.le_of_lt hw))
  apply clear_corr (Rat.pow_pos ht) (Rat.pow_pos ht)
  rw [grid_length, n, Rat.natCast_mul, Rat.natCast_pow]
  simp only [← Lean.Grind.Semiring.pow_add]
  exact pow_mono (by decide)

end Plank.Rows
