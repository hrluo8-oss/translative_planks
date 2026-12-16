module
public import Plank.Scales

/-!
# A dyadic row estimate from cap counts

Truncate the inverse-square weight at distance q. When we double q,
only points at distance at most 2q can lose weight, and each loses at
most 1/q². This works for lists, including repeated directions.
-/

@[expose] public section
namespace Plank.Atlas
open Plank.Scale
set_option exponentiation.threshold 2048

variable {D : Type}

private def weight (q r : Rat) : Rat :=
  if r ≤ q then 1 / q^2 else 1 / r^2

private def energy (xs : List D) (f : D → Rat) (q : Rat) : Rat :=
  (xs.map (fun v => weight q (f v))).sum

private theorem weight_le {q : Rat} (hq : 0 < q) (r : Rat) :
    weight q r ≤ 1 / q^2 := by
  unfold weight
  split
  · exact Rat.le_refl
  · have h : q ≤ r := by grind
    have hr : 0 < r := by grind
    have hs : q^2 ≤ r^2 := by
      rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hq))
        (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hr))
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) hq)
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) hr)
    rw [Rat.div_mul_cancel (a:=1) (b:=q^2) (Rat.ne_of_gt (Rat.pow_pos hq)),
      Rat.mul_comm _ (q^2), Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hr))]
    grind

private theorem energy_le (xs : List D) (f : D → Rat) {q : Rat} (hq : 0 < q) :
    energy xs f q ≤ (xs.length : Rat) / (q*q) := by
  induction xs with
  | nil => simp [energy, Rat.div_def]
  | cons v xs ih =>
    change weight q (f v) + energy xs f q ≤ _
    have hv := weight_le hq (f v)
    rw [Rat.pow_succ, Rat.pow_one] at hv
    rw [List.length_cons, Rat.natCast_add]
    simp only [Rat.div_def] at hv ih ⊢
    grind

private theorem double_step (xs : List D) (f : D → Rat) {q : Rat} (hq : 0 < q) :
    energy xs f q ≤ energy xs f (q*2) +
      (xs.countP (fun v => decide (f v ≤ q*2)) : Rat) * (1 / q^2) := by
  induction xs with
  | nil => simp [energy]; grind
  | cons v xs ih =>
    change weight q (f v) + energy xs f q ≤ weight (q*2) (f v) + energy xs f (q*2) + _
    rw [List.countP_cons, Rat.natCast_add]
    by_cases h : f v ≤ q*2
    · have hv := weight_le hq (f v)
      have hn : 0 ≤ weight (q*2) (f v) := by
        rw [weight, ite_eq_left h, Rat.div_def, Rat.one_mul]
        exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by grind)))
      simp only [decide_eq_true h, ↓reduceIte]
      grind
    · have he : weight q (f v) = weight (q*2) (f v) := by
        rw [weight, weight, ite_eq_right h, ite_eq_right (show ¬ f v ≤ q by grind)]
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      grind

set_option maxRecDepth 8192 in
private theorem powers_large (s : Nat) : 4 * (k s * 512) + 1 ≤ T s := by
  have step (i j : Nat) (hi : 1 ≤ i) (h : 4 * (i * 512) + 1 ≤ j) :
      4 * ((i+1) * 512) + 1 ≤ j*2 := by omega
  have h (j : Nat) : 4 * ((j + 16) * 512) + 1 ≤ 2^(j+16) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j.succ + 16 = (j+16)+1 by omega, Nat.pow_succ]
      exact step _ _ (by omega) ih
  unfold T
  have h16 : k s - 16 + 16 = k s := by unfold k; omega
  simpa only [h16] using h (k s - 16)

private theorem one_level {q b C L Z : Rat} (hq : 0 < q) (hb : 0 < b)
    (h : Z * b * b ≤ L * C * (q*2)^2) :
    Z * (1 / q^2) ≤ L * C * 4 / (b*b) := by
  have hq2 : 0 < q^2 := Rat.pow_pos hq
  have hb2 := Rat.mul_pos hb hb
  apply Rat.le_of_mul_le_mul_right _ hb2
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb2)]
  apply Rat.le_of_mul_le_mul_right _ hq2
  calc
    _ = (Z * b * b) * (1 / q^2 * q^2) := by grind
    _ = Z * b * b := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hq2), Rat.mul_one]
    _ ≤ _ := h
    _ = _ := by grind

private theorem dyadic (xs : List D) (f : D → Rat) {b C : Rat} (hb : 0 < b)
    (hcap : ∀ r : Rat, 1 ≤ r →
      ((xs.countP (fun v => decide (f v ≤ r))) : Rat) * b * b ≤ (xs.length : Rat) * C * r^2)
    (m : Nat) :
    energy xs f 1 ≤ energy xs f (2^m) + (m : Rat) * ((xs.length : Rat) * C * 4 / (b*b)) := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    have hq : 1 ≤ (2:Rat)^m := by
      have h : 1 ≤ (2:Nat)^m := Nat.pow_pos (by decide)
      simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h
    have hp : 0 < (2:Rat)^m := by grind
    have hs := double_step xs f hp
    have h := one_level hp hb (hcap ((2:Rat)^m * 2) (by grind))
    rw [Rat.pow_succ, Rat.natCast_add]
    grind

/-- A quadratic upper bound on each cap gives an inverse-square row bound. -/
theorem cap_row {s : Nat} {C : Rat} (xs : List D) (f : D → Rat)
    (hp : ∀ v, 1 ≤ f v) (hC : C ≤ (T s : Rat))
    (hcap : ∀ r : Rat, 1 ≤ r →
      ((xs.countP (fun v => decide (f v ≤ r))) : Rat) * (n s : Rat) * n s ≤
        (xs.length : Rat) * C * r^2) :
    (xs.map fun v => 1 / (f v)^2).sum ≤
      (xs.length : Rat) * (T s : Rat)^2 / ((n s : Rat) * (n s : Rat)) := by
  have he : energy xs f 1 = (xs.map fun v => 1 / (f v)^2).sum := by
    have hw (v : D) : weight 1 (f v) = 1 / (f v)^2 := by
      unfold weight
      split
      · rw [show f v = 1 by have := hp v; grind]
      · rfl
    simp only [energy, hw]
  have hn := Rat.natCast_pos.mpr (n_pos s)
  have h := dyadic xs f hn hcap (k s * 512)
  have hn2 : (2:Rat)^(k s * 512) = (n s : Rat) := by
    rw [n, T, ← Nat.pow_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  rw [he, hn2] at h
  apply Rat.le_trans h
  apply Rat.le_trans (Rat.add_le_add_right.mpr (energy_le xs f hn))
  have hfactor : 1 + ((k s * 512 : Nat) : Rat) * C * 4 ≤ (T s : Rat)^2 := by
    have hf := Rat.natCast_le_natCast.mpr (powers_large s)
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hf
    have h1 : (1:Rat) ≤ (T s : Rat) :=
      Rat.natCast_le_natCast.mpr (show 1 ≤ T s from T_pos s)
    have hp := Rat.mul_le_mul_of_nonneg_right hf (Rat.natCast_nonneg (a:=T s))
    have hh := Rat.mul_le_mul_of_nonneg_left hC (Rat.natCast_nonneg (a:=k s * 512))
    grind
  have hx := Rat.mul_le_mul_of_nonneg_left hfactor (Rat.natCast_nonneg (a:=xs.length))
  have hy := Rat.mul_le_mul_of_nonneg_right hx
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hn hn)))
  simp only [Rat.div_def]
  grind

end Plank.Atlas
