module
public import Plank.Variance

/-!
# Leaving one decision out of a Bernoulli sample

Omitting a specified index gives the remaining experiment on the list with
that index erased. We keep the omission probability as a factor instead of
dividing by it, so the identities hold even if the index is always taken.
-/

public section

namespace Plank.Omit

open Plank.Variance

variable {α : Type u} {xs : List α} {p c : α → Rat} {f : List α → Rat} {i : α}

/-- Each occurrence contributes its own retention probability to the mean size. -/
theorem expect_length (p : α → Rat) (xs : List α) :
    expect p xs (fun ys => (ys.length : Rat)) = (xs.map p).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [expect, List.length_cons, Rat.natCast_add, List.map_cons, List.sum_cons]
    rw [expect_add_const p xs (fun ys => (ys.length : Rat)), ih]
    change p i * ((xs.map p).sum + 1) + (1 - p i) * (xs.map p).sum = _
    grind

private theorem expect_constant (p : α → Rat) (xs : List α) (b : Rat) :
    expect p xs (fun _ => b) = b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [expect, ih]
    grind

private theorem expect_congr {g : List α → Rat} (p : α → Rat)
    (h : ∀ ys, ys.Sublist xs → f ys = g ys) :
    expect p xs f = expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h [] (.refl _)
  | cons i xs ih =>
    have ha := ih (f := fun ys => f (i :: ys)) (g := fun ys => g (i :: ys))
      (fun ys hs => h (i :: ys) (hs.cons_cons i))
    have hb := ih (f := f) (g := g) (fun ys hs => h ys (hs.cons i))
    simp only [expect, ha, hb]

variable [DecidableEq α]

/-- An exact expectation identity for the subexperiment in which `i` is omitted. -/
theorem expect_omit (p : α → Rat) (hxs : xs.Nodup) (hi : i ∈ xs) (f : List α → Rat) :
    expect p xs (fun ys => if i ∉ ys then f ys else 0) =
      (1 - p i) * expect p (xs.erase i) f := by
  induction xs generalizing f with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hxs
    by_cases he : i = j
    · subst j
      have hrest : expect p xs (fun ys => if i ∉ ys then f ys else 0) = expect p xs f := by
        apply expect_congr
        intro ys hs
        exact ite_eq_left (fun hmem => hj (hs.subset hmem))
      rw [List.erase_cons_head, expect, hrest]
      simp [expect_constant, Rat.zero_add]
    · have him : i ∈ xs := (List.mem_cons.mp hi).resolve_left he
      have ha : expect p xs (fun ys => if i ∉ j :: ys then f (j :: ys) else 0) =
          (1 - p i) * expect p (xs.erase i) (fun ys => f (j :: ys)) := by
        simpa [List.mem_cons, he] using ih ht him (fun ys => f (j :: ys))
      rw [List.erase_cons_tail (by simpa using Ne.symm he), expect, ha, ih ht him f, expect]
      grind

/-- Joint probability of omitting `i` and observing a given event. -/
theorem prob_omit (p : α → Rat) (hxs : xs.Nodup) (hi : i ∈ xs)
    (event : List α → Prop) [DecidablePred event] :
    prob p xs (fun ys => i ∉ ys ∧ event ys) = (1 - p i) * prob p (xs.erase i) event := by
  unfold prob
  rw [← expect_omit p hxs hi]
  apply expect_congr
  intro ys _
  by_cases h : i ∉ ys <;> simp [h]

/-- Identity for a lower-tail event, before any probabilistic estimate. -/
theorem prob_omit_lt (p : α → Rat) (hxs : xs.Nodup) (hi : i ∈ xs)
    (f : List α → Rat) (a : Rat) :
    prob p xs (fun ys => i ∉ ys ∧ f ys < a) =
      (1 - p i) * prob p (xs.erase i) (fun ys => f ys < a) :=
  prob_omit p hxs hi (fun ys => f ys < a)

/-- Lower-tail bound for an unsampled index, expressed as an unconditional
probability. Only the oscillations on the other indices enter the sum. -/
theorem prob_omit_lt_le (hp : Valid p xs) (hxs : xs.Nodup) (hi : i ∈ xs)
    (hf : Bounded (xs.erase i) c f) {a t : Rat} (ht : 0 < t)
    (hmean : a + t ≤ expect p (xs.erase i) f) :
    prob p xs (fun ys => i ∉ ys ∧ f ys < a) ≤
      ((xs.erase i).map fun j => c j ^ 2).sum / t ^ 2 := by
  have hp' : Valid p (xs.erase i) := fun j hj => hp j (List.mem_of_mem_erase hj)
  have hprob : 0 ≤ prob p (xs.erase i) (fun ys => f ys < a) := by
    unfold prob
    refine Rat.le_trans (b := expect p (xs.erase i) (fun _ => 0)) (by rw [expect_constant]; exact Rat.le_refl) ?_
    apply expect_mono hp'
    intro ys _
    split <;> decide
  rw [prob_omit_lt p hxs hi]
  refine Rat.le_trans ?_ (prob_lt_le hp' hf ht hmean)
  have h0 := (hp i hi).1
  have hle := Rat.mul_le_mul_of_nonneg_right (show 1 - p i ≤ 1 by grind) hprob
  simpa only [Rat.one_mul] using hle

end Plank.Omit
