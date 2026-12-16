module
public import Plank.Replacement

/-!
# Cancellation by translating a finite set

The maps T permute the list of points. After changing variables in the
narrow term, the only remaining difference is between w (T x) and w x.
The test F need only be unchanged when the translated weight is nonzero.
This allows cyclic shifts of a finite box with zero weights near its boundary.
-/

@[expose] public section

namespace Plank.Translation

open Plank.Replacement Plank.Sampling

variable {X : Type u}

private theorem perm_sum {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_diff (xs : List X) (f g h : X → Rat)
    (he : ∀ x ∈ xs, f x - g x = h x) :
    (xs.map f).sum - (xs.map g).sum = (xs.map h).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.sub_self]
  | cons x xs ih =>
    have h₁ := he x List.mem_cons_self
    have h₂ := ih (fun y hy => he y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem sum_scale (xs : List X) (f : X → Rat) (c : Rat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- Reindexing the first term by one permutation moves the difference
of indicators onto the weights. -/
theorem one_shift (xs : List X) (T : X → X) (w F : X → Rat) (hit : X → Bool)
    (hperm : (xs.map T).Perm xs)
    (hF : ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x) :
    (xs.map fun x => w x * F x * (I (hit x) - I (hit (T x)))).sum =
    (xs.map fun x => (w (T x) - w x) * F x * I (hit (T x))).sum := by
  have hp := perm_sum (hperm.map (fun x => w x * F x * I (hit x)))
  rw [List.map_map] at hp
  rw [← sum_diff xs (fun x => w x * F x * I (hit x))
    (fun x => w x * F x * I (hit (T x)))
    (fun x => w x * F x * (I (hit x) - I (hit (T x)))) (fun _ _ => by grind), ← hp]
  apply sum_diff
  intro x hx
  simp only [Function.comp_apply]
  by_cases hz : w (T x) = 0
  · rw [hz]; grind
  · rw [hF x hx hz]; grind

private theorem sum_shifts (xs : List X) (shifts : List (X → X))
    (w F : X → Rat) (hit : X → Bool)
    (hperm : ∀ T ∈ shifts, (xs.map T).Perm xs)
    (hF : ∀ T ∈ shifts, ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x) :
    (xs.map fun x => w x * F x * ((shifts.length : Rat) * I (hit x) -
      (shifts.map fun T => I (hit (T x))).sum)).sum =
    (shifts.map fun T =>
      (xs.map fun x => (w (T x) - w x) * F x * I (hit (T x))).sum).sum := by
  induction shifts with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hz := ih (by simp) (by simp)
      grind
  | cons T ts ih =>
    have h₁ := one_shift xs T w F hit (hperm T List.mem_cons_self)
      (hF T List.mem_cons_self)
    have h₂ := ih (fun S hS => hperm S (List.mem_cons_of_mem T hS))
      (fun S hS => hF S (List.mem_cons_of_mem T hS))
    rw [List.map_cons, List.sum_cons, ← h₁, ← h₂]
    have step := sum_diff xs
      (fun x => w x * F x * (((T :: ts).length : Rat) * I (hit x) -
        ((T :: ts).map fun S => I (hit (S x))).sum))
      (fun x => w x * F x * (I (hit x) - I (hit (T x))))
      (fun x => w x * F x * ((ts.length : Rat) * I (hit x) -
        (ts.map fun S => I (hit (S x))).sum)) (by
          intro x _
          simp only [List.length_cons, List.map_cons, List.sum_cons, Rat.natCast_add]
          grind)
    grind

/-- No normalization or sign constraint on the point weights is necessary
for the cancellation identity. -/
theorem cancellation (xs : List X) (shifts : List (X → X))
    (w F : X → Rat) (hit : X → Bool) {β : Rat}
    (hnorm : β * (shifts.length : Rat) = 1)
    (hperm : ∀ T ∈ shifts, (xs.map T).Perm xs)
    (hF : ∀ T ∈ shifts, ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x) :
    (xs.map fun x => w x * F x * (I (hit x) -
      β * (shifts.map fun T => I (hit (T x))).sum)).sum =
    β * (shifts.map fun T =>
      (xs.map fun x => (w (T x) - w x) * F x * I (hit (T x))).sum).sum := by
  rw [← sum_shifts xs shifts w F hit hperm hF, ← sum_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  grind

private theorem abs_parts {z r : Rat} (h : z.abs ≤ r) : z ≤ r ∧ -z ≤ r := by
  rcases Rat.le_total (a := 0) (b := z) with hz | hz
  · rw [Rat.abs_of_nonneg hz] at h; grind
  · rw [Rat.abs_of_nonpos hz] at h; grind

private theorem abs_scale (c z : Rat) (hc : 0 ≤ c) : (c * z).abs = c * z.abs := by
  rcases Rat.le_total (a := 0) (b := z) with hz | hz
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg hc hz), Rat.abs_of_nonneg hz]
  · have he := Rat.mul_le_mul_of_nonneg_left hz hc
    rw [Rat.abs_of_nonpos (show c * z ≤ 0 by grind), Rat.abs_of_nonpos hz]
    grind

private theorem abs_mul (c z : Rat) : (c * z).abs = c.abs * z.abs := by
  rcases Rat.le_total (a := 0) (b := c) with h | h
  · rw [abs_scale c z h, Rat.abs_of_nonneg h]
  · rw [Rat.abs_of_nonpos h, ← abs_scale _ _ (by grind), Rat.neg_mul, Rat.abs_neg]

private theorem sum_bound (xs : List X) (f g : X → Rat) (L : Rat)
    (h : ∀ x ∈ xs, (f x).abs ≤ L * g x) :
    (xs.map f).sum.abs ≤ L * (xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero, Rat.abs_zero]; exact Rat.le_refl
  | cons x xs ih =>
    have h₁ := abs_parts (h x List.mem_cons_self)
    have h₂ := abs_parts (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    simp only [List.map_cons, List.sum_cons]
    rcases Rat.le_total (a := 0) (b := f x + (xs.map f).sum) with hz | hz
    · rw [Rat.abs_of_nonneg hz]; grind
    · rw [Rat.abs_of_nonpos hz]; grind

private theorem sum_ones (xs : List X) : (xs.map fun _ => (1 : Rat)).sum = (xs.length : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add]
    grind

/-- Uniform change of the weights times the largest absolute mass on a
translated narrow set bounds the entire signed sum. -/
theorem cancellation_bound (xs : List X) (shifts : List (X → X))
    (w F : X → Rat) (hit : X → Bool) {β L C : Rat}
    (hnorm : β * (shifts.length : Rat) = 1) (hβ : 0 ≤ β)
    (hperm : ∀ T ∈ shifts, (xs.map T).Perm xs)
    (hF : ∀ T ∈ shifts, ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x)
    (hL : 0 ≤ L) (hchange : ∀ T ∈ shifts, ∀ x ∈ xs, (w (T x) - w x).abs ≤ L)
    (hmass : ∀ T ∈ shifts, (xs.map fun x => (F x).abs * I (hit (T x))).sum ≤ C) :
    (xs.map fun x => w x * F x * (I (hit x) -
      β * (shifts.map fun T => I (hit (T x))).sum)).sum.abs ≤ L * C := by
  rw [cancellation xs shifts w F hit hnorm hperm hF, abs_scale _ _ hβ]
  let error := fun T : X → X =>
    (xs.map fun x => (w (T x) - w x) * F x * I (hit (T x))).sum
  have hs (T : X → X) (hT : T ∈ shifts) : (error T).abs ≤ L * C := by
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (hmass T hT) hL)
    apply sum_bound
    intro x hx
    cases ht : hit (T x) with
    | false =>
      simp only [I, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero, Rat.abs_zero]
      exact Rat.le_refl
    | true =>
      simp only [I, ↓reduceIte, Rat.mul_one, abs_mul]
      exact Rat.mul_le_mul_of_nonneg_right (hchange T hT x hx) Rat.abs_nonneg
  have hv := sum_bound shifts error (fun _ => 1) (L * C)
    (fun T hT => by simpa only [Rat.mul_one] using hs T hT)
  rw [sum_ones] at hv
  have hu := Rat.mul_le_mul_of_nonneg_left hv hβ
  change β * (shifts.map error).sum.abs ≤ L * C
  refine Rat.le_trans hu ?_
  rw [Rat.mul_comm (L * C), ← Rat.mul_assoc, hnorm, Rat.one_mul]
  exact Rat.le_refl

/-- If the translated narrow sets partition the wide set on the support
of the weights, their sum of indicators can be replaced by the wide indicator. -/
theorem wide_bound (xs : List X) (shifts : List (X → X))
    (w F : X → Rat) (hit wide : X → Bool) {β L C : Rat}
    (hnorm : β * (shifts.length : Rat) = 1) (hβ : 0 ≤ β)
    (hperm : ∀ T ∈ shifts, (xs.map T).Perm xs)
    (hF : ∀ T ∈ shifts, ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x)
    (hL : 0 ≤ L) (hchange : ∀ T ∈ shifts, ∀ x ∈ xs, (w (T x) - w x).abs ≤ L)
    (hmass : ∀ T ∈ shifts, (xs.map fun x => (F x).abs * I (hit (T x))).sum ≤ C)
    (hwide : ∀ x ∈ xs, w x ≠ 0 →
      I (wide x) = (shifts.map fun T => I (hit (T x))).sum) :
    (xs.map fun x => w x * F x * (I (hit x) - β * I (wide x))).sum.abs ≤ L * C := by
  have he :
      (xs.map fun x => w x * F x * (I (hit x) - β * I (wide x))) =
      (xs.map fun x => w x * F x * (I (hit x) -
        β * (shifts.map fun T => I (hit (T x))).sum)) := by
    apply List.map_congr_left
    intro x hx
    by_cases hz : w x = 0
    · simp only [hz, Rat.zero_mul]
    · rw [hwide x hx hz]
  rw [he]
  exact cancellation_bound xs shifts w F hit hnorm hβ hperm hF hL hchange hmass

/-- With normalized weights, the same estimate gives the signed correlation
in the form used by the sampling argument. In this case the list of points
is nonempty, so the bound on changes already implies that L is nonnegative. -/
theorem weighted_wide_bound (xs : List X) (shifts : List (X → X))
    (w F : X → Rat) (hit wide : X → Bool) {β L C : Rat}
    (hw : (xs.map w).sum = 1)
    (hnorm : β * (shifts.length : Rat) = 1) (hβ : 0 ≤ β)
    (hperm : ∀ T ∈ shifts, (xs.map T).Perm xs)
    (hF : ∀ T ∈ shifts, ∀ x ∈ xs, w (T x) ≠ 0 → F (T x) = F x)
    (hchange : ∀ T ∈ shifts, ∀ x ∈ xs, (w (T x) - w x).abs ≤ L)
    (hmass : ∀ T ∈ shifts, (xs.map fun x => (F x).abs * I (hit (T x))).sum ≤ C)
    (hwide : ∀ x ∈ xs, w x ≠ 0 →
      I (wide x) = (shifts.map fun T => I (hit (T x))).sum) :
    (weighted xs (fun x => w x * (I (hit x) - β * I (wide x))) F).abs ≤ L * C := by
  have hx : xs ≠ [] := by
    intro h
    rw [h, List.map_nil, List.sum_nil] at hw
    grind
  have ht : shifts ≠ [] := by
    intro h
    rw [h, List.length_nil] at hnorm
    grind
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hx
  obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ ht
  have hL := Rat.le_trans Rat.abs_nonneg (hchange T hT x hx)
  have he :
      weighted xs (fun y => w y * (I (hit y) - β * I (wide y))) F =
      (xs.map fun y => w y * F y * (I (hit y) - β * I (wide y))).sum := by
    unfold weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    grind
  rw [he]
  exact wide_bound xs shifts w F hit wide hnorm hβ hperm hF hL hchange hmass hwide

end Plank.Translation
