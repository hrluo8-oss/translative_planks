module
public import Std

/-!
# Rescaling the two geometric estimates

Clearing the separation d replaces the angular denominator by the shell index
k. The inequalities r ≤ D t and Q = D t^512 then leave only fixed powers of t.
-/
@[expose] public section
namespace Plank.Rows
open Lean.Grind
set_option exponentiation.threshold 2048

private theorem tpower {t : Rat} (ht : 1 ≤ t) (m : Nat) : 1 ≤ t^m := by
  induction m with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ m ih =>
    rw [Rat.pow_succ]
    have h := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ t by grind)
    rw [Rat.one_mul] at h
    exact Rat.le_trans ht h

private theorem save {t c : Rat} (ht : 1 ≤ t) (hc : c ≤ t) (m g : Nat) :
    c*t^m ≤ t^(m+(g+1)) := by
  have hp : 0 ≤ t := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right (tpower ht g) hp
  rw [Rat.one_mul, ← Rat.pow_succ] at h₁
  rw [Semiring.pow_add, Rat.mul_comm c]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hc h₁) (Rat.pow_nonneg hp)

private theorem overlap_coef {t : Rat} (ht : 48000 ≤ t) :
    4000 * (t*t) * t^16 * t^488 * t^512 ≤ t^512*t^512 := by
  calc
    _ = 4000 * ((t*t)*t^16*t^488*t^512) := by simp only [Rat.mul_assoc]
    _ ≤ _ := by
      rw [show t*t = t^2 by grind]
      simp only [← Semiring.pow_add]
      exact save (t:=t) (c:=4000) (by grind) (by grind) 1018 5

private theorem corr_coef {t : Rat} (ht : 48000 ≤ t) :
    48000 * (t*t*t) * t^16 * t^488 * t^512 * t^512 ≤ t^512*t^512*t^512 := by
  calc
    _ = 48000 * ((t*t*t)*t^16*t^488*t^512*t^512) := by simp only [Rat.mul_assoc]
    _ ≤ _ := by
      rw [show t*t*t = t^3 by grind]
      simp only [← Semiring.pow_add]
      exact save (t:=t) (c:=48000) (by grind) ht 1531 4

private theorem clear_common {x y z b d : Rat} (hz : 0 < z) (hb : 0 < b)
    (hd : 0 < d) (h : x*z*b ≤ y) : x/d ≤ y/(z*(b*d)) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hz (Rat.mul_pos hb hd))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hz (Rat.mul_pos hb hd)))]
  calc
    _ = x/d*d*z*b := by grind
    _ ≤ _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]; exact h

private theorem overlap_inner {t D Q r A B C : Rat} (hp : 0 < t)
    (hD : 0 < D) (hq : Q = D*C) (hr : 0 ≤ r) (hr' : r ≤ D*t)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (he : 4000 * (t*t) * A * B * C ≤ C*C) :
    500*Q^4*r*(A*r)*B*(8*C) ≤ Q^6 := by
  have hQ : 0 < Q := by rw [hq]; exact Rat.mul_pos hD hc
  have h₁ := Rat.mul_le_mul_of_nonneg_right hr' hr
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr' (Rat.le_of_lt (Rat.mul_pos hD hp))
  have hs := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h₁ h₂)
    (Rat.mul_nonneg (show (0:Rat) ≤ 4000 by grind)
      (Rat.le_of_lt (Rat.mul_pos ha (Rat.mul_pos hb hc))))
  have hcoef := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt (Rat.mul_pos hD hD))
  have hn : 500*r*(A*r)*B*(8*C) ≤ Q*Q := by
    rw [hq]
    grind
  have hh := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt (Rat.pow_pos (n:=4) hQ))
  grind

private theorem corr_inner {t D Q r A B C : Rat} (hp : 0 < t)
    (hD : 0 < D) (hq : Q = D*C) (hr : 0 ≤ r) (hr' : r ≤ D*t)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (he : 48000 * (t*t*t) * A * B * C * C ≤ C*C*C) :
    750*Q^3*r^2*(A*r)*B*((8*C)^2) ≤ Q^6 := by
  have hQ : 0 < Q := by rw [hq]; exact Rat.mul_pos hD hc
  have hDt := Rat.le_of_lt (Rat.mul_pos hD hp)
  have h₁ := Rat.mul_le_mul_of_nonneg_right hr' hr
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr' hDt
  have h₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h₁ h₂) hr
  have h₄ := Rat.mul_le_mul_of_nonneg_left hr' (Rat.mul_nonneg hDt hDt)
  have hs := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h₃ h₄)
    (Rat.mul_nonneg (show (0:Rat) ≤ 48000 by grind)
      (Rat.le_of_lt (Rat.mul_pos ha (Rat.mul_pos hb (Rat.mul_pos hc hc)))))
  have hcoef := Rat.mul_le_mul_of_nonneg_left he
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hD hD) hD))
  have hn : 750*r^2*(A*r)*B*((8*C)^2) ≤ Q*Q*Q := by
    rw [hq]
    grind
  have hh := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt (Rat.pow_pos (n:=3) hQ))
  grind

theorem overlap_scale {t D Q r d k : Rat} (ht : 48000 ≤ t) (hD : 0 < D)
    (hQ : Q = D * t^512) (hr : 0 ≤ r) (hr' : r ≤ D*t) (hd : 0 < d)
    (hk : k = 8 * t^512 * d) :
    500 * Q^4 * r * (t^16 * r) / d ≤ Q^6 / (t^488 * k) := by
  have hp : 0 < t := by grind
  rw [hk]
  exact clear_common (Rat.pow_pos hp) (Rat.mul_pos (by grind) (Rat.pow_pos hp)) hd
    (overlap_inner hp hD hQ hr hr' (Rat.pow_pos hp) (Rat.pow_pos hp)
      (Rat.pow_pos hp) (overlap_coef ht))

theorem corr_scale {t D Q r d k : Rat} (ht : 48000 ≤ t) (hD : 0 < D)
    (hQ : Q = D * t^512) (hr : 0 ≤ r) (hr' : r ≤ D*t) (hd : 0 < d)
    (hk : k = 8 * t^512 * d) :
    750 * Q^3 * r^2 * (t^16 * r) / d^2 ≤ Q^6 / (t^488 * k^2) := by
  have hp : 0 < t := by grind
  rw [hk, CommSemiring.mul_pow]
  exact clear_common (Rat.pow_pos hp)
    (Rat.pow_pos (Rat.mul_pos (by grind) (Rat.pow_pos hp))) (Rat.pow_pos hd)
    (corr_inner hp hD hQ hr hr' (Rat.pow_pos hp) (Rat.pow_pos hp)
      (Rat.pow_pos hp) (corr_coef ht))

end Plank.Rows
