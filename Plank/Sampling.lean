module

public import Plank.Variance

/-!
# Zero-count estimation by thinning

Given a count t, retain each of its t members with probability 1/20.  The
function `weight m` of the retained count estimates the indicator of t = 0.
We give a uniform bias bound and a bound on the size of the weights.

All arithmetic is exact. The only probability calculation is the recursion
for expectation under independent Bernoulli trials. We model both sets of
sampled planks by independent sublists, then combine the two samples in a
single experiment. The final bound covers signed sums on a finite point set.
-/

@[expose] public section

namespace Plank.Sampling

/-- Probability of retaining an index. -/
def p : Rat := 1 / 20

/-- Probability of omitting an index. -/
def q : Rat := 19 / 20

/-- Expectation of f of the number of successes in t Bernoulli trials. -/
def binomial : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | t + 1, f => q * binomial t f + p * binomial t (fun j => f (j + 1))

/-- The target value for a count t. -/
def zeroCount : Nat → Rat
  | 0 => 1
  | _ + 1 => 0

/-- m steps of the finite-difference recurrence, evaluated at sample size j. -/
def weight : Nat → Nat → Rat
  | 0, _ => 0
  | m + 1, 0 => p + q * weight m 0
  | m + 1, j + 1 => q * (weight m (j + 1) - weight m j)

private theorem one_le_two_pow (m : Nat) : (1 : Rat) ≤ 2 ^ m := by
  induction m with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ m ih => rw [Rat.pow_succ]; grind

private theorem weight_bounds (m j : Nat) :
    -((2 : Rat)^m) ≤ weight m j ∧ weight m j ≤ (2 : Rat)^m := by
  induction m generalizing j with
  | zero => rw [weight, Rat.pow_zero]; grind
  | succ m ih =>
    rw [Rat.pow_succ]
    cases j with
    | zero =>
      rw [weight]
      have h := ih 0
      have h' := one_le_two_pow m
      unfold p q
      grind
    | succ j =>
      rw [weight]
      have h := ih j
      have h' := ih (j + 1)
      unfold q
      grind

/-- The sampled weight is bounded independently of the count. -/
theorem weight_bound (m j : Nat) : (weight m j).abs ≤ (2 : Rat)^m := by
  have h := weight_bounds m j
  rcases Rat.le_total (a := 0) (b := weight m j) with h0 | h0
  · rw [Rat.abs_of_nonneg h0]
    exact h.2
  · rw [Rat.abs_of_nonpos h0]
    grind

private theorem binomial_diff (t : Nat) (f g : Nat → Rat) :
    binomial t (fun j => q * (f j - g j)) = q * (binomial t f - binomial t g) := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [binomial, ih]
    grind

private theorem binomial_weight_step (m t : Nat) :
    binomial (t + 1) (weight (m + 1)) - q * binomial t (weight (m + 1)) =
      q * (binomial (t + 1) (weight m) - binomial t (weight m)) := by
  rw [binomial, binomial]
  have h : (fun j => weight (m + 1) (j + 1)) =
      (fun j => q * (weight m (j + 1) - weight m j)) := by
    funext j
    rw [weight]
  rw [h, binomial_diff t (fun j => weight m (j + 1)) (weight m)]
  unfold p q
  grind

/-- Error of the estimate, with sign chosen as target minus expectation. -/
def err (m t : Nat) : Rat := zeroCount t - binomial t (weight m)

private theorem err_zero (m : Nat) : err (m + 1) 0 = q * err m 0 := by
  simp only [err, zeroCount, binomial, weight]
  unfold p q
  grind

private theorem err_step (m t : Nat) :
    err (m + 1) (t + 1) - q * err m (t + 1) =
    q * (err (m + 1) t - err m t) := by
  have h := binomial_weight_step m t
  unfold err
  rw [zeroCount]
  grind

/-- Sum of squared errors at counts 0 through t, including both endpoints. -/
def energy (m : Nat) : Nat → Rat
  | 0 => err m 0 ^ 2
  | t + 1 => energy m t + err m (t + 1) ^ 2

private theorem sq_nonneg (x : Rat) : 0 ≤ x ^ 2 :=
  Lean.Grind.OrderedRing.sq_nonneg

private theorem energy_nonneg (m t : Nat) : 0 ≤ energy m t := by
  induction t with
  | zero => exact sq_nonneg _
  | succ t ih => exact Rat.add_nonneg ih (sq_nonneg _)

/-- A local identity that telescopes when the error recurrence is substituted. -/
private theorem square_identity (x y : Rat) :
    x^2 + 19 * (x - y)^2 = q * y^2 + 20 * (x - q * y)^2 := by
  unfold q
  grind

private theorem energy_with_remainder (m t : Nat) :
    energy (m + 1) t + 19 * (err (m + 1) t - err m t)^2 ≤ q * energy m t := by
  induction t with
  | zero =>
    rw [energy, energy, square_identity, err_zero]
    grind
  | succ t ih =>
    rw [energy, energy, Rat.add_assoc, square_identity, err_step]
    have h := sq_nonneg (err (m + 1) t - err m t)
    unfold q at *
    grind

/-- Each weight iteration contracts the squared error on every prefix. -/
theorem energy_contraction (m t : Nat) :
    energy (m + 1) t ≤ q * energy m t := by
  have hr := energy_with_remainder m t
  have hs := sq_nonneg (err (m + 1) t - err m t)
  grind

private theorem binomial_zero (t : Nat) : binomial t (weight 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [binomial]
    have h : (fun j => weight 0 (j + 1)) = weight 0 := by funext j; rfl
    rw [h, ih]
    grind

private theorem energy_initial (t : Nat) : energy 0 t = 1 := by
  induction t with
  | zero => simp only [energy, err, zeroCount, binomial_zero]; grind
  | succ t ih => rw [energy, ih, err, zeroCount, binomial_zero]; grind

theorem energy_bound (m t : Nat) : energy m t ≤ q ^ m := by
  induction m with
  | zero => rw [energy_initial, Rat.pow_zero]; exact Rat.le_refl
  | succ m ih =>
    apply Rat.le_trans (energy_contraction m t)
    rw [Rat.pow_succ, Rat.mul_comm (q ^ m)]
    exact Rat.mul_le_mul_of_nonneg_left ih (by unfold q; grind)

/-- The square of the bias is bounded uniformly in the original count t. -/
theorem bias_bound (m t : Nat) :
    (zeroCount t - binomial t (weight m)) ^ 2 ≤ (19 / 20 : Rat)^m := by
  apply Rat.le_trans (b := energy m t) _ (energy_bound m t)
  change err m t ^ 2 ≤ energy m t
  cases t with
  | zero => exact Rat.le_refl
  | succ t =>
    rw [energy]
    have h := energy_nonneg m t
    grind

private theorem dyadic_rate (k : Nat) : q ^ (28 * k) ≤ ((1/2 : Rat)^k)^2 := by
  induction k with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | succ k ih =>
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add, Rat.pow_succ (1/2 : Rat)]
    have hq : q ^ 28 ≤ (1/2 : Rat)^2 := by unfold q; grind
    have h₁ := Rat.mul_le_mul_of_nonneg_left hq
      (Rat.pow_nonneg (a := q) (n := 28 * k) (by unfold q; grind))
    have h₂ := Rat.mul_le_mul_of_nonneg_right ih (sq_nonneg (1/2))
    grind

private theorem abs_le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (hsq : x^2 ≤ y^2) :
    x.abs ≤ y := by
  have he : x.abs ^ 2 = x ^ 2 := by
    rcases Rat.le_total (a:=0) (b:=x) with h | h
    · rw [Rat.abs_of_nonneg h]
    · rw [Rat.abs_of_nonpos h]; grind
  apply Classical.byContradiction
  intro h
  have hlt := Rat.not_le.mp h
  have hpos := Rat.mul_pos (a:=x.abs - y) (b:=x.abs + y) (by grind) (by grind)
  have heq : (x.abs - y) * (x.abs + y) = x.abs ^ 2 - y ^ 2 := by grind
  grind

/-- A fully discrete choice of the number of iterations. Each block of 28
iterations halves the uniform error bound. -/
theorem dyadic_bias_bound (k t : Nat) :
    (zeroCount t - binomial t (weight (28 * k))).abs ≤ (1/2 : Rat)^k :=
  abs_le_of_sq_le (Rat.pow_nonneg (by grind))
    (Rat.le_trans (bias_bound _ _) (dyadic_rate k))

section Sublists
open Plank.Variance
variable {α : Type u}

/-- Each member of xs is independently retained with probability p. Only
members satisfying hit contribute to the observed count. -/
theorem expect_count (xs : List α) (hit : α → Bool) (f : Nat → Rat) :
    expect (fun _ => p) xs (fun ys => f (ys.countP hit)) =
      binomial (xs.countP hit) f := by
  induction xs generalizing f with
  | nil => simp only [expect, List.countP_nil, binomial]
  | cons i xs ih =>
    cases h : hit i with
    | false =>
      simp only [expect, List.countP_cons, h, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, ih]
      grind
    | true =>
      simp only [expect, List.countP_cons, h, ↓reduceIte]
      rw [ih (fun j => f (j + 1)), ih f, binomial]
      unfold p q
      grind

/-- Expected estimation error for the thinned sublist of planks, with
arbitrary incidence pattern at the point in question. -/
theorem sublist_bias_bound (k : Nat) (xs : List α) (hit : α → Bool) :
    (zeroCount (xs.countP hit) -
      expect (fun _ => p) xs (fun ys => weight (28 * k) (ys.countP hit))).abs ≤
      (1/2 : Rat)^k := by
  rw [expect_count]
  exact dyadic_bias_bound _ _

/-- Probability that no chosen widened plank at the point is present. -/
def missProb (β : α → Rat) (xs : List α) (hit : α → Bool) : Rat :=
  (xs.map (fun i => if hit i then 1 - β i else 1)).prod

private theorem expect_zero (β : α → Rat) (xs : List α) :
    expect β xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [expect, ih]; grind

theorem expect_miss (β : α → Rat) (xs : List α) (hit : α → Bool) :
    expect β xs (fun ys => zeroCount (ys.countP hit)) = missProb β xs hit := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold missProb at *
    cases h : hit i with
    | false =>
      simp only [List.map_cons, List.prod_cons, expect, List.countP_cons,
        h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      grind
    | true =>
      have hz (t : Nat) : zeroCount (t + 1) = 0 := rfl
      simp only [List.map_cons, List.prod_cons, expect, List.countP_cons,
        h, ↓reduceIte, hz, expect_zero, ih]
      grind

theorem missProb_valid {β : α → Rat} {xs : List α} (hβ : Valid β xs) (hit : α → Bool) :
    0 ≤ missProb β xs hit ∧ missProb β xs hit ≤ 1 := by
  unfold missProb
  induction xs with
  | nil => rw [List.map_nil, List.prod_nil]; grind
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons]
    have h := ih hβ.tail
    obtain ⟨h₀, h₁⟩ := hβ i List.mem_cons_self
    cases hi : hit i with
    | false => simpa using h
    | true =>
      simp only [↓reduceIte]
      have hp : 0 ≤ 1 - β i := by grind
      exact ⟨Rat.mul_nonneg hp h.1,
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h.2 hp) (by grind)⟩

/-- The unnormalized test at a point, with thin sample A and wide sample C.
Here hit and wide are the two respective incidence predicates. -/
def test (m : Nat) (hit wide : α → Bool) (A C : List α) : Rat :=
  weight m (A.countP hit) * zeroCount (C.countP wide)

theorem test_bound (m : Nat) (hit wide : α → Bool) (A C : List α) :
    (test m hit wide A C).abs ≤ (2 : Rat)^m := by
  unfold test
  cases C.countP wide with
  | zero => rw [zeroCount, Rat.mul_one]; exact weight_bound _ _
  | succ j =>
    rw [zeroCount, Rat.mul_zero, Rat.abs_zero]
    exact Rat.pow_nonneg (by grind)

/-- Expected test for two independent samples on the two lists of indices.
The first list may be the surviving indices with one fixed index removed. -/
def meanTest (m : Nat) (thin thick : List α) (hit wide : α → Bool) (β : α → Rat) : Rat :=
  expect β thick fun C => expect (fun _ => p) thin fun A => test m hit wide A C

theorem meanTest_eq (m : Nat) (thin thick : List α) (hit wide : α → Bool) (β : α → Rat) :
    meanTest m thin thick hit wide β =
      binomial (thin.countP hit) (weight m) * missProb β thick wide := by
  have h (C : List α) :
      expect (fun _ => p) thin (fun A => test m hit wide A C) =
      binomial (thin.countP hit) (weight m) * zeroCount (C.countP wide) := by
    unfold test
    simp only [Rat.mul_comm _ (zeroCount (C.countP wide))]
    rw [expect_scale, expect_count]
  unfold meanTest
  simp only [h]
  rw [expect_scale, expect_miss]

private theorem mul_abs_le {x z : Rat} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (x * z).abs ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg h hz), Rat.abs_of_nonneg h]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hz' h
  · have h₁ := Rat.mul_le_mul_of_nonneg_right h hz
    have h₂ := Rat.mul_le_mul_of_nonneg_left hz' (show 0 ≤ -x by grind)
    rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos h]
    grind

/-- The error after including the second independent sample of widened
planks is still uniformly at most 2^(-k). -/
theorem meanTest_bias_bound (k : Nat) (thin thick : List α) (hit wide : α → Bool)
    {β : α → Rat} (hβ : Valid β thick) :
    (zeroCount (thin.countP hit) * missProb β thick wide -
      meanTest (28 * k) thin thick hit wide β).abs ≤ (1/2 : Rat)^k := by
  have dist (x y z : Rat) : x * z - y * z = (x - y) * z := by grind
  rw [meanTest_eq, dist]
  obtain ⟨h₁, h₂⟩ := missProb_valid hβ wide
  exact Rat.le_trans (mul_abs_le h₁ h₂) (dyadic_bias_bound k _)

/-- The bounded test used for the directional estimate. -/
def H (m : Nat) (hit wide : α → Bool) (A C : List α) : Rat :=
  (1/2 : Rat)^m * test m hit wide A C

private theorem half_two (m : Nat) : (1/2 : Rat)^m * 2^m = 1 := by
  rw [← Lean.Grind.CommSemiring.mul_pow,
      show (1/2 : Rat) * 2 = 1 by grind, Lean.Grind.Semiring.one_pow]

private theorem abs_scale (a x : Rat) (ha : 0 ≤ a) :
    (a * x).abs = a * x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg ha h), Rat.abs_of_nonneg h]
  · have hn := Rat.mul_le_mul_of_nonneg_left h ha
    rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos h]
    grind

theorem H_bound (m : Nat) (hit wide : α → Bool) (A C : List α) :
    (H m hit wide A C).abs ≤ 1 := by
  have hp : 0 ≤ (1/2 : Rat)^m := Rat.pow_nonneg (by grind)
  rw [H, abs_scale _ _ hp]
  have h := Rat.mul_le_mul_of_nonneg_left (test_bound m hit wide A C) hp
  rw [half_two] at h
  exact h

/-- Undoing the normalization before taking the bias recovers the same
estimate. Both expectations are over independent sublists. -/
theorem H_bias_bound (k : Nat) (thin thick : List α) (hit wide : α → Bool)
    {β : α → Rat} (hβ : Valid β thick) :
    (zeroCount (thin.countP hit) * missProb β thick wide -
      2 ^ (28 * k) * expect β thick (fun C =>
        expect (fun _ => p) thin (fun A => H (28 * k) hit wide A C))).abs ≤
      (1/2 : Rat)^k := by
  unfold H
  simp only [expect_scale]
  rw [← Rat.mul_assoc, Rat.mul_comm ((2 : Rat) ^ _), half_two, Rat.one_mul]
  exact meanTest_bias_bound k thin thick hit wide hβ

private theorem abs_pair {x : Rat} (h : x.abs ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  rcases Rat.le_total (a:=0) (b:=x) with h₀ | h₀
  · rw [Rat.abs_of_nonneg h₀] at h
    grind
  · rw [Rat.abs_of_nonpos h₀] at h
    grind

private theorem H_change (m : Nat) (hit wide : α → Bool) (A C A' C' : List α) :
    (H m hit wide A C - H m hit wide A' C').abs ≤ 2 := by
  have h := abs_pair (H_bound m hit wide A C)
  have h' := abs_pair (H_bound m hit wide A' C')
  rcases Rat.le_total (a := 0) (b := H m hit wide A C - H m hit wide A' C') with h₀ | h₀
  · rw [Rat.abs_of_nonneg h₀]; grind
  · rw [Rat.abs_of_nonpos h₀]; grind

/-- Inserting a thin plank only affects the test inside its widened plank. -/
theorem H_thin_bounded (m : Nat) (hit wide : α → Bool) (thin C : List α)
    (hsub : ∀ i, hit i = true → wide i = true) :
    Bounded thin (fun i => if wide i then 2 else 0) (fun A => H m hit wide A C) := by
  intro pre i post _
  cases hi : wide i with
  | true =>
    simp only [hi, ↓reduceIte]
    exact H_change _ _ _ _ _ _ _
  | false =>
    have hh : hit i = false := by
      cases ha : hit i with
      | false => rfl
      | true => exact Bool.noConfusion (hi.symm.trans (hsub i ha))
    simp only [H, test, List.countP_append, List.countP_cons, hi, hh, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, Rat.sub_self, Rat.abs_zero]
    exact Rat.le_refl

/-- Inserting a wide plank has the same bound, without a containment hypothesis. -/
theorem H_wide_bounded (m : Nat) (hit wide : α → Bool) (A thick : List α) :
    Bounded thick (fun i => if wide i then 2 else 0) (fun C => H m hit wide A C) := by
  intro pre i post _
  cases hi : wide i with
  | true =>
    simp only [hi, ↓reduceIte]
    exact H_change _ _ _ _ _ _ _
  | false =>
    simp only [H, test, List.countP_append, List.countP_cons, hi, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, Rat.sub_self, Rat.abs_zero]
    exact Rat.le_refl

end Sublists

section FiniteSums

open Plank.Variance
variable {α : Type u} {X : Type v}

/-- A finite integral, allowing signed weights. In the comparison argument
the weight at a point includes the factor D_i at that point. -/
def weighted (points : List X) (d f : X → Rat) : Rat :=
  (points.map (fun x => d x * f x)).sum

theorem expect_weighted (p₀ : α → Rat) (xs : List α) (points : List X)
    (d : X → Rat) (f : X → List α → Rat) :
    expect p₀ xs (fun ys => weighted points d (fun x => f x ys)) =
    weighted points d (fun x => expect p₀ xs (f x)) := by
  unfold weighted
  induction points with
  | nil => simp only [List.map_nil, List.sum_nil, expect_zero]
  | cons x points ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expect_add, expect_scale, ih]

private theorem abs_le_parts {x y : Rat} (h : x.abs ≤ y) : x ≤ y ∧ -x ≤ y := by
  rcases Rat.le_total (a:=0) (b:=x) with h₀ | h₀
  · rw [Rat.abs_of_nonneg h₀] at h; grind
  · rw [Rat.abs_of_nonpos h₀] at h; grind

private theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a:=0) (b:=x) with h₀ | h₀
  · rw [abs_scale _ _ h₀, Rat.abs_of_nonneg h₀]
  · rw [Rat.abs_of_nonpos h₀, ← abs_scale _ _ (by grind), Rat.neg_mul, Rat.abs_neg]

theorem weighted_error (points : List X) (d f g b : X → Rat) (c : Rat)
    (h : ∀ x, (f x - c * g x).abs ≤ b x) :
    (weighted points d f - c * weighted points d g).abs ≤
      weighted points (fun x => (d x).abs) b := by
  unfold weighted
  induction points with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero, Rat.sub_self, Rat.abs_zero]
           exact Rat.le_refl
  | cons x points ih =>
    have hx := Rat.mul_le_mul_of_nonneg_left (h x) (Rat.abs_nonneg (x := d x))
    rw [← abs_mul] at hx
    have h₁ := abs_le_parts hx
    have h₂ := abs_le_parts ih
    simp only [List.map_cons, List.sum_cons]
    have step (a e : Rat) :
        d x * f x + a - c * (d x * g x + e) =
        d x * (f x - c * g x) + (a - c * e) := by grind
    rw [step]
    rcases Rat.le_total (a:=0) (b:=d x * (f x - c * g x) +
      ((points.map (fun x => d x * f x)).sum - c * (points.map (fun x => d x * g x)).sum))
      with hh | hh
    · rw [Rat.abs_of_nonneg hh]; grind
    · rw [Rat.abs_of_nonpos hh]; grind

/-- Coordinate bounds for finite sums follow by summing the corresponding
pointwise bounds against the absolute values of the weights. -/
theorem weighted_bounded (points : List X) (d : X → Rat) (xs : List α)
    (f : X → List α → Rat) (cost : X → α → Rat)
    (h : ∀ x, Bounded xs (cost x) (f x)) :
    Bounded xs (fun i => weighted points (fun x => (d x).abs) (fun x => cost x i))
      (fun ys => weighted points d (fun x => f x ys)) := by
  intro pre i post hs
  simpa only [Rat.one_mul] using weighted_error points d
    (fun x => f x (pre ++ i :: post)) (fun x => f x (pre ++ post))
    (fun x => cost x i) 1 (fun x => by simpa only [Rat.one_mul] using h x pre i post hs)

/-- Use one list for the experiment. A true tag marks a narrow plank and
a false tag marks a widened plank. -/
def retain (narrow : α → Bool) (β : α → Rat) (i : α) : Rat :=
  if narrow i then p else β i

theorem retain_valid (narrow : α → Bool) {β : α → Rat} {xs : List α}
    (hβ : Valid β xs) : Valid (retain narrow β) xs := by
  intro i hi
  unfold retain
  cases h : narrow i with
  | false => exact hβ i hi
  | true => simp only [↓reduceIte, p]; grind

/-- The law of one sample split by the tags is the product of the two
independent sublist laws. The original order of the indices is arbitrary. -/
theorem expect_split (narrow : α → Bool) (β : α → Rat) (xs : List α)
    (f : List α → List α → Rat) :
    expect (retain narrow β) xs (fun ys =>
      f (ys.filter narrow) (ys.filter (fun i => !(narrow i)))) =
    expect β (xs.filter (fun i => !(narrow i))) (fun C =>
      expect (fun _ => p) (xs.filter narrow) (fun A => f A C)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    cases hi : narrow i with
    | true =>
      simp only [expect, List.filter_cons, hi, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih (fun A C => f (i :: A) C), ih f, expect_add, expect_scale, expect_scale]
      simp only [retain, hi, ↓reduceIte]
    | false =>
      simp only [expect, List.filter_cons, hi, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [ih (fun A C => f A (i :: C)), ih f]
      simp only [retain, hi, Bool.false_eq_true, ↓reduceIte]

/-- Evaluate the normalized test on a single sublist, using the tags. -/
def sampleH (m : Nat) (narrow hit wide : α → Bool) (ys : List α) : Rat :=
  H m hit wide (ys.filter narrow) (ys.filter (fun i => !(narrow i)))

/-- The exact product in the deletion identity at a fixed point. -/
def target (narrow hit wide : α → Bool) (β : α → Rat) (xs : List α) : Rat :=
  zeroCount ((xs.filter narrow).countP hit) *
    missProb β (xs.filter (fun i => !(narrow i))) wide

theorem sampleH_bias_bound (k : Nat) (narrow hit wide : α → Bool)
    (xs : List α) {β : α → Rat} (hβ : Valid β xs) :
    (target narrow hit wide β xs -
      2 ^ (28 * k) * expect (retain narrow β) xs (sampleH (28 * k) narrow hit wide)).abs ≤
      (1/2 : Rat)^k := by
  unfold sampleH target
  rw [expect_split narrow β xs (H (28 * k) hit wide)]
  exact H_bias_bound k _ _ _ _ (fun i hi => hβ i (List.mem_filter.mp hi).1)

theorem sampleH_bounded (m : Nat) (narrow hit wide : α → Bool)
    (xs : List α) (hsub : ∀ i, hit i = true → wide i = true) :
    Bounded xs (fun i => if wide i then 2 else 0) (sampleH m narrow hit wide) := by
  intro pre i post _
  cases hi : narrow i with
  | true =>
    simp only [sampleH, List.filter_append, List.filter_cons, hi, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact H_thin_bounded m hit wide _ _ hsub _ i _ (.refl _)
  | false =>
    simp only [sampleH, List.filter_append, List.filter_cons, hi, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    exact H_wide_bounded m hit wide _ _ _ i _ (.refl _)

/-- A finite weighted sum of the pointwise tests, evaluated on one sample. -/
def Y (m : Nat) (points : List X) (d : X → Rat) (narrow : α → Bool)
    (hit wide : X → α → Bool) (ys : List α) : Rat :=
  weighted points d (fun x => sampleH m narrow (hit x) (wide x) ys)

/-- Twice the mass of the i-th widened plank for the absolute weights. -/
def oscillation (points : List X) (d : X → Rat) (wide : X → α → Bool) (i : α) : Rat :=
  weighted points (fun x => (d x).abs) (fun x => if wide x i then 2 else 0)

theorem Y_bounded (m : Nat) (points : List X) (d : X → Rat) (narrow : α → Bool)
    (hit wide : X → α → Bool) (xs : List α)
    (hsub : ∀ x i, hit x i = true → wide x i = true) :
    Bounded xs (oscillation points d wide) (Y m points d narrow hit wide) :=
  weighted_bounded points d xs (fun x => sampleH m narrow (hit x) (wide x))
    (fun x i => if wide x i then 2 else 0)
    (fun x => sampleH_bounded m narrow (hit x) (wide x) xs (hsub x))

theorem weighted_const (points : List X) (d : X → Rat) (c : Rat) :
    weighted points d (fun _ => c) = c * (points.map d).sum := by
  unfold weighted
  induction points with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
  | cons x points ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- A pointwise error of 2^(-k) costs at most 2^(-k) times the absolute mass
after summing, even when the weights have mixed signs. -/
theorem Y_bias_bound (k : Nat) (points : List X) (d : X → Rat) (narrow : α → Bool)
    (hit wide : X → α → Bool) (xs : List α) {β : α → Rat} (hβ : Valid β xs) :
    (weighted points d (fun x => target narrow (hit x) (wide x) β xs) -
      2 ^ (28 * k) * expect (retain narrow β) xs
        (Y (28 * k) points d narrow hit wide)).abs ≤
      (1/2 : Rat)^k * (points.map (fun x => (d x).abs)).sum := by
  unfold Y
  rw [expect_weighted _ _ _ _ (fun x => sampleH (28 * k) narrow (hit x) (wide x)),
    ← weighted_const]
  exact weighted_error _ _ _ _ _ _ (fun x =>
    sampleH_bias_bound k narrow (hit x) (wide x) xs hβ)

/-- A sufficiently large value of the deletion product forces a large
mean for the weighted test. The hypothesis includes the cost of the bias. -/
theorem Y_mean_ge (k : Nat) (points : List X) (d : X → Rat) (narrow : α → Bool)
    (hit wide : X → α → Bool) (xs : List α) {β : α → Rat} (hβ : Valid β xs)
    {u : Rat}
    (hgap : 2 ^ (28 * k) * u + (1/2 : Rat)^k * (points.map (fun x => (d x).abs)).sum ≤
      weighted points d (fun x => target narrow (hit x) (wide x) β xs)) :
    u ≤ expect (retain narrow β) xs (Y (28 * k) points d narrow hit wide) := by
  have h := (abs_le_parts (Y_bias_bound k points d narrow hit wide xs hβ)).1
  exact Rat.le_of_mul_le_mul_left (c := (2 : Rat)^(28 * k)) (by grind)
    (Rat.pow_pos (by grind))

/-- Individual failure bound on the experiment with the tested index
omitted. No independence between tests at different indices is needed. -/
theorem Y_prob_lt_le (k : Nat) (points : List X) (d : X → Rat) (narrow : α → Bool)
    (hit wide : X → α → Bool) (xs : List α) {β : α → Rat} (hβ : Valid β xs)
    (hsub : ∀ x i, hit x i = true → wide x i = true)
    {a t : Rat} (ht : 0 < t)
    (hgap : 2 ^ (28 * k) * (a + t) + (1/2 : Rat)^k * (points.map (fun x => (d x).abs)).sum ≤
      weighted points d (fun x => target narrow (hit x) (wide x) β xs)) :
    prob (retain narrow β) xs (fun ys => Y (28 * k) points d narrow hit wide ys < a) ≤
      (xs.map (fun i => oscillation points d wide i ^ 2)).sum / t^2 :=
  prob_lt_le (retain_valid narrow hβ) (Y_bounded _ _ _ _ _ _ _ hsub) ht
    (Y_mean_ge k points d narrow hit wide xs hβ hgap)

end FiniteSums

end Plank.Sampling
