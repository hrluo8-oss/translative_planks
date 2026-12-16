module

public import Plank.Product

/-!
# An exceptional pair bound for finite product draws

Sum the off-diagonal costs over ordered pairs. Reordering the product along
the second coordinate of a pair converts the one-direction row bound into
an average bound. Markov's inequality then controls the exceptional draws.
-/

@[expose] public section

namespace Plank.PairBound

open Plank.Product

universe u v
variable {D : Type u} {X : Type v} {n : Nat}

/-- Total cost of the ordered pairs of distinct indices. -/
def pairSum (cost : D → D → Rat) (x : Fin n → D) : Rat :=
  ((List.finRange n).map fun i =>
    (((List.finRange n).erase i).map (fun j => cost (x i) (x j))).sum).sum

/-- A draw is exceptional when its total pair cost exceeds e. -/
def pairBad (cost : D → D → Rat) (e : Rat) (x : Fin n → D) : Bool :=
  decide (e < pairSum cost x)

private theorem sum_perm {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_add (xs : List X) (f g : X → Rat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_nonneg (xs : List X) (f : X → Rat) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Add bounds on a family of functions over a common list of draws. -/
private theorem sum_upper {A : Type u} (xs : List X) (ys : List A) (f : A → X → Rat)
    {p q : Rat} (h : ∀ i ∈ ys, p * (xs.map (f i)).sum ≤ q) :
    p * (xs.map fun x => (ys.map fun i => f i x).sum).sum ≤ ys.length * q := by
  induction ys with
  | nil =>
    clear h
    have hz : (xs.map (fun _ => (0:Rat))).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]; grind
    simp [hz]
  | cons i ys ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add,
      Rat.natCast_ofNat]
    rw [sum_add xs (f i) (fun x => (ys.map fun j => f j x).sum), Rat.mul_add]
    grind

/-- Uniformly bounded row sums control the combined sum over disjoint fibers. -/
private theorem sum_fibers (xs : List X) (fib : X → List D) (f : D → Rat)
    {p q : Rat} (h : ∀ x ∈ xs, p * ((fib x).map f).sum ≤ q * (fib x).length) :
    p * ((xs.flatMap fib).map f).sum ≤ q * (xs.flatMap fib).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      Rat.natCast_add, Rat.mul_add, Rat.mul_add]
    grind

/-- For an off-diagonal pair, vary only the second coordinate.
The first coordinate stays fixed, so we can apply its row bound. -/
theorem one_pair (us : List D) (cost : D → D → Rat) (i j : Fin n) (hne : us ≠ []) (hij : i ≠ j)
    {p q : Rat} (hrow : ∀ u ∈ us, p * (us.map (cost u)).sum ≤ q * us.length) :
    p * ((draws us n).map (fun x => cost (x i) (x j))).sum ≤ q * (draws us n).length := by
  obtain ⟨bases, hp⟩ := coordinate_fibers us j
  rw [sum_perm (hp.map (fun x => cost (x i) (x j))), hp.length_eq]
  apply sum_fibers
  intro x hx
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
  have hmem : update x j v ∈ draws us n := hp.mem_iff.mpr
    (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
  have hi := mem_draws.mp hmem i
  rw [update_other x j v hij] at hi
  simpa only [List.map_map, Function.comp_def, update_other _ _ _ hij, update_self,
    List.length_map] using hrow (x i) hi

/-- Summing the row bounds over all ordered pairs gives an expected total
cost of at most e/2. -/
theorem mean_bound (us : List D) (cost : D → D → Rat) (n : Nat) (e : Rat)
    (he : 0 < e) (hne : us ≠ [])
    (hrow : ∀ u ∈ us, 2 * (n : Rat) * n * (us.map (cost u)).sum ≤ e * us.length) :
    2 * ((draws us n).map (pairSum cost)).sum ≤ e * (draws us n).length := by
  by_cases hn : n = 0
  · subst n
    simp [draws, pairSum]
    grind
  have hnp : 0 < (n : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
  let xs := draws us n
  let full := List.finRange n
  let p : Rat := 2 * (n : Rat) * n
  let q : Rat := e * xs.length
  have hq : 0 ≤ q := Rat.mul_nonneg (Rat.le_of_lt he) Rat.natCast_nonneg
  let f (i j : Fin n) (x : Fin n → D) := cost (x i) (x j)
  have hpair (i : Fin n) (j : Fin n) (hj : j ∈ full.erase i) :
      p * (xs.map (f i j)).sum ≤ q := by
    have hij : i ≠ j := by
      intro eq
      subst j
      exact (List.nodup_finRange n).not_mem_erase hj
    exact one_pair us cost i j hne hij hrow
  have hi (i : Fin n) (_ : i ∈ full) :
      p * (xs.map fun x => ((full.erase i).map fun j => f i j x).sum).sum ≤ (n : Rat) * q := by
    have hlen : (full.erase i).length ≤ n :=
      Nat.le_trans List.length_erase_le (Nat.le_of_eq List.length_finRange)
    exact Rat.le_trans (sum_upper xs (full.erase i) (f i) (hpair i))
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlen) hq)
  have hsum := sum_upper xs full (fun i x => ((full.erase i).map fun j => f i j x).sum) hi
  change p * (xs.map (pairSum cost)).sum ≤ (List.finRange n).length * ((n:Rat) * q) at hsum
  rw [List.length_finRange] at hsum
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hnp hnp)
  change (n:Rat) * n * (2 * (xs.map (pairSum cost)).sum) ≤ (n:Rat) * n * q
  calc
    _ = p * (xs.map (pairSum cost)).sum := by unfold p; grind
    _ ≤ _ := hsum
    _ = _ := (Rat.mul_assoc _ _ _).symm

private theorem threshold_count (xs : List X) (f : X → Rat) (e : Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) :
    e * (xs.countP (fun x => decide (e < f x)) : Rat) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h0 := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.countP_cons, List.map_cons, List.sum_cons, Rat.natCast_add]
    by_cases hh : e < f x
    · simp only [decide_eq_true hh, ite_true, Rat.natCast_ofNat]
      grind
    · simp only [decide_eq_false hh, Bool.false_eq_true, ite_false, Rat.natCast_ofNat]
      grind

/-- At most half the draws have pair cost above the given positive threshold. -/
theorem markov (us : List D) (cost : D → D → Rat) (n : Nat) (e : Rat)
    (he : 0 < e) (hne : us ≠ []) (hc : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ cost u v)
    (hrow : ∀ u ∈ us, 2 * (n : Rat) * n * (us.map (cost u)).sum ≤ e * us.length) :
    2 * (draws us n).countP (pairBad cost e) ≤ (draws us n).length := by
  have hnon (x : Fin n → D) (hx : x ∈ draws us n) : 0 ≤ pairSum cost x := by
    have hmem := mem_draws.mp hx
    unfold pairSum
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    exact hc _ (hmem i) _ (hmem j)
  have hc' := threshold_count (draws us n) (pairSum cost) e hnon
  have hmean := mean_bound us cost n e he hne hrow
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_ofNat]
  apply Rat.le_of_mul_le_mul_left _ he
  rw [← Rat.mul_assoc, Rat.mul_comm e, Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc' (by decide)) hmean

/-- A version with a uniform upper bound R on all row averages. -/
theorem markov_of_row_mean (us : List D) (cost : D → D → Rat) (n : Nat) (e R : Rat)
    (he : 0 < e) (hne : us ≠ []) (hc : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ cost u v)
    (hrow : ∀ u ∈ us, (us.map (cost u)).sum ≤ R * us.length)
    (hnum : 2 * (n : Rat) * n * R ≤ e) :
    2 * (draws us n).countP (pairBad cost e) ≤ (draws us n).length := by
  apply markov us cost n e he hne hc
  intro u hu
  have hp : 0 ≤ 2 * (n : Rat) * n :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg
  have h := Rat.mul_le_mul_of_nonneg_left (hrow u hu) hp
  rw [← Rat.mul_assoc] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hnum Rat.natCast_nonneg)

end Plank.PairBound
