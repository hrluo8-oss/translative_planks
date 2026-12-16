module
public import Std

/-!
# Bounded differences for independent Bernoulli decisions

A sample is an order-preserving sublist of the input indices. Each occurrence
of index `i` is retained independently with probability `p i`. We allow the
probabilities to vary and work with exact rational arithmetic.

Conditioning on the first decision gives a variance decomposition. The two
conditional means differ by at most the oscillation of that coordinate, since
we can use the same random tail in both branches.
-/

@[expose] public section

namespace Plank.Variance

variable {α : Type u}

/-- Expectation over independent sublist sampling. -/
def expect (p : α → Rat) : List α → (List α → Rat) → Rat
  | [], f => f []
  | i :: xs, f =>
    p i * expect p xs (fun ys => f (i :: ys)) + (1 - p i) * expect p xs f

/-- Each retention probability used by the experiment is in the unit interval. -/
def Valid (p : α → Rat) (xs : List α) : Prop :=
  ∀ i ∈ xs, 0 ≤ p i ∧ p i ≤ 1

/-- Inserting coordinate `i` at its position changes the observable by at most
`c i`. Only sublists of the experiment need to satisfy this condition. -/
def Bounded (xs : List α) (c : α → Rat) (f : List α → Rat) : Prop :=
  ∀ (pre : List α) (i : α) (post : List α), (pre ++ i :: post).Sublist xs →
    (f (pre ++ i :: post) - f (pre ++ post)).abs ≤ c i

/-- The variance, expressed using the first two moments. -/
def variance (p : α → Rat) (xs : List α) (f : List α → Rat) : Rat :=
  expect p xs (fun ys => f ys ^ 2) - (expect p xs f) ^ 2

/-- Probability of a decidable event on the sample. -/
def prob (p : α → Rat) (xs : List α) (event : List α → Prop)
    [DecidablePred event] : Rat :=
  expect p xs fun ys => if event ys then 1 else 0

variable {p c : α → Rat} {xs : List α} {f g : List α → Rat} {i : α}

theorem Valid.tail (hp : Valid p (i :: xs)) : Valid p xs :=
  fun j hj => hp j (List.mem_cons_of_mem i hj)

theorem Bounded.skip (hf : Bounded (i :: xs) c f) : Bounded xs c f :=
  fun pre j post hs => hf pre j post (hs.cons i)

theorem Bounded.take (hf : Bounded (i :: xs) c f) :
    Bounded xs c (fun ys => f (i :: ys)) :=
  fun pre j post hs => hf (i :: pre) j post (hs.cons_cons i)

/-- Monotonicity needs only pointwise comparison on possible outcomes. -/
theorem expect_mono (hp : Valid p xs) (h : ∀ ys, ys.Sublist xs → f ys ≤ g ys) :
    expect p xs f ≤ expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h [] (.refl _)
  | cons i xs ih =>
    obtain ⟨h0, h1⟩ := hp i List.mem_cons_self
    have ha := ih (f := fun ys => f (i :: ys)) (g := fun ys => g (i :: ys))
      hp.tail (fun ys hs => h (i :: ys) (hs.cons_cons i))
    have hb := ih (f := f) (g := g) hp.tail (fun ys hs => h ys (hs.cons i))
    have hu := Rat.mul_le_mul_of_nonneg_left ha h0
    have hv := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 - p i by grind)
    simp only [expect]
    grind

theorem expect_affine (p : α → Rat) (xs : List α) (f : List α → Rat) (a b : Rat) :
    expect p xs (fun ys => a * f ys + b) = a * expect p xs f + b := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    simp only [expect]
    rw [ih (fun ys => f (i :: ys)), ih f]
    grind

theorem expect_add_const (p : α → Rat) (xs : List α) (f : List α → Rat) (b : Rat) :
    expect p xs (fun ys => f ys + b) = expect p xs f + b := by
  simpa using expect_affine p xs f 1 b

theorem expect_scale (p : α → Rat) (xs : List α) (f : List α → Rat) (a : Rat) :
    expect p xs (fun ys => a * f ys) = a * expect p xs f := by
  simpa only [Rat.add_zero] using expect_affine p xs f a 0

theorem expect_add (p : α → Rat) (xs : List α) (f g : List α → Rat) :
    expect p xs (fun ys => f ys + g ys) = expect p xs f + expect p xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons i xs ih =>
    simp only [expect]
    rw [ih (fun ys => f (i :: ys)) (fun ys => g (i :: ys)), ih f g]
    grind

theorem expect_centered_sq (p : α → Rat) (xs : List α) (f : List α → Rat) :
    expect p xs (fun ys => (f ys - expect p xs f) ^ 2) = variance p xs f := by
  let m := expect p xs f
  have h : (fun ys => (f ys - m) ^ 2) =
      fun ys => f ys ^ 2 + ((-2 * m) * f ys + m ^ 2) := by
    funext ys
    grind
  change expect p xs (fun ys => (f ys - m) ^ 2) = _
  rw [h, expect_add, expect_affine]
  unfold variance
  dsimp [m]
  grind

/-- Total variance, conditioning on whether the first index is retained. -/
theorem variance_cons (p : α → Rat) (i : α) (xs : List α) (f : List α → Rat) :
    variance p (i :: xs) f =
      p i * variance p xs (fun ys => f (i :: ys)) + (1 - p i) * variance p xs f +
      p i * (1 - p i) * (expect p xs (fun ys => f (i :: ys)) - expect p xs f) ^ 2 := by
  simp only [variance, expect]
  grind

private theorem abs_le_pair {a b : Rat} (h : a.abs ≤ b) : a ≤ b ∧ -a ≤ b := by
  rcases (Rat.le_total (a := 0) (b := a)) with h0 | h0
  · rw [Rat.abs_of_nonneg h0] at h
    grind
  · rw [Rat.abs_of_nonpos h0] at h
    grind

private theorem sq_le_sq {a b : Rat} (h₁ : a ≤ b) (h₂ : -a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h := Rat.mul_nonneg (show 0 ≤ b - a by grind) (show 0 ≤ b + a by grind)
  grind

/-- Coupling the two branches with an identical tail sample bounds the
difference of conditional means. -/
theorem mean_gap_sq_le (hp : Valid p xs) (hf : Bounded (i :: xs) c f) :
    (expect p xs (fun ys => f (i :: ys)) - expect p xs f) ^ 2 ≤ (c i) ^ 2 := by
  have h (ys : List α) (hs : ys.Sublist xs) :
      f (i :: ys) - f ys ≤ c i ∧ -(f (i :: ys) - f ys) ≤ c i :=
    abs_le_pair (hf [] i ys (hs.cons_cons i))
  have ha := expect_mono (f := fun ys => f (i :: ys)) (g := fun ys => f ys + c i)
    hp (fun ys hs => by have ha' := (h ys hs).1; grind)
  have hb := expect_mono (f := f) (g := fun ys => f (i :: ys) + c i)
    hp (fun ys hs => by have hb' := (h ys hs).2; grind)
  rw [expect_add_const] at ha
  rw [expect_add_const p xs (fun ys => f (i :: ys))] at hb
  apply sq_le_sq <;> grind

/-- Weighted bounded differences, retaining each Bernoulli variance factor. -/
theorem variance_le_weighted (hp : Valid p xs) (hf : Bounded xs c f) :
    variance p xs f ≤ (xs.map fun i => p i * (1 - p i) * (c i) ^ 2).sum := by
  induction xs generalizing f with
  | nil =>
    simp only [variance, expect, List.map_nil, List.sum_nil]
    grind
  | cons i xs ih =>
    obtain ⟨h0, h1⟩ := hp i List.mem_cons_self
    have hq : 0 ≤ 1 - p i := by grind
    have ht := Rat.mul_le_mul_of_nonneg_left (ih hp.tail hf.take) h0
    have hs := Rat.mul_le_mul_of_nonneg_left (ih hp.tail hf.skip) hq
    have hg := Rat.mul_le_mul_of_nonneg_left (mean_gap_sq_le hp.tail hf)
      (Rat.mul_nonneg h0 hq)
    rw [variance_cons, List.map_cons, List.sum_cons]
    grind

private theorem weighted_cost_le (hp : Valid p xs) (c : α → Rat) :
    (xs.map fun i => p i * (1 - p i) * (c i) ^ 2).sum ≤ (xs.map fun i => (c i) ^ 2).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih =>
    obtain ⟨h0, h1⟩ := hp i List.mem_cons_self
    have hsq : 0 ≤ p i ^ 2 := Rat.pow_nonneg h0
    have hw : p i * (1 - p i) ≤ 1 := by grind
    have hterm := Rat.mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (c i) ^ 2 from Lean.Grind.OrderedRing.sq_nonneg)
    have hrest := ih hp.tail
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The variance is at most the sum of the squared coordinate oscillations. -/
theorem variance_le (hp : Valid p xs) (hf : Bounded xs c f) :
    variance p xs f ≤ (xs.map fun i => (c i) ^ 2).sum :=
  Rat.le_trans (variance_le_weighted hp hf) (weighted_cost_le hp c)

/-- Chebyshev for any event on which the absolute deviation is at least `t`.
The event only has to satisfy this implication on sublists of `xs`. -/
theorem chebyshev (hp : Valid p xs) {t : Rat} (ht : 0 < t)
    {event : List α → Prop} [DecidablePred event]
    (h : ∀ ys, ys.Sublist xs → event ys → t ≤ (f ys - expect p xs f).abs) :
    prob p xs event ≤ variance p xs f / t ^ 2 := by
  have hpt : ∀ ys, ys.Sublist xs →
      t ^ 2 * (if event ys then (1 : Rat) else 0) ≤ (f ys - expect p xs f) ^ 2 := by
    intro ys hs
    split
    · next he =>
        rw [Rat.mul_one]
        have hd := h ys hs he
        rcases (Rat.le_total (a := 0) (b := f ys - expect p xs f)) with h0 | h0
        · rw [Rat.abs_of_nonneg h0] at hd
          exact sq_le_sq hd (by grind)
        · rw [Rat.abs_of_nonpos h0] at hd
          have hs' := sq_le_sq hd (by grind)
          grind
    · rw [Rat.mul_zero]
      exact Lean.Grind.OrderedRing.sq_nonneg
  have hv := expect_mono (f := fun ys => t ^ 2 * (if event ys then 1 else 0))
    (g := fun ys => (f ys - expect p xs f) ^ 2) hp hpt
  rw [expect_scale p xs (fun ys => if event ys then 1 else 0), expect_centered_sq] at hv
  have hpos : 0 < t ^ 2 := by
    have hm := Rat.mul_pos ht ht
    grind
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.div_mul_cancel (Rat.ne_of_lt hpos).symm, Rat.mul_comm]
  exact hv

/-- If the mean exceeds `a` by at least `t`, the probability of a value
strictly below `a` is bounded by the sum of squared oscillations divided by
`t²`. This is the lower-tail estimate used in the sampling argument. -/
theorem prob_lt_le (hp : Valid p xs) (hf : Bounded xs c f)
    {a t : Rat} (ht : 0 < t) (hmean : a + t ≤ expect p xs f) :
    prob p xs (fun ys => f ys < a) ≤ (xs.map fun i => (c i) ^ 2).sum / t ^ 2 := by
  have h : ∀ ys, ys.Sublist xs → f ys < a → t ≤ (f ys - expect p xs f).abs := by
    intro ys _ hy
    rw [Rat.abs_of_nonpos (show f ys - expect p xs f ≤ 0 by grind)]
    grind
  refine Rat.le_trans (chebyshev (event := fun ys => f ys < a) hp ht h) ?_
  have hpos : 0 < t ^ 2 := by
    have hm := Rat.mul_pos ht ht
    grind
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.div_mul_cancel (Rat.ne_of_lt hpos).symm, Rat.div_mul_cancel (Rat.ne_of_lt hpos).symm]
  exact variance_le hp hf

end Plank.Variance
