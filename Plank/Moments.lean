module
public import Plank.MomentFibers
import all Plank.PairBound

/-!
# A sixteenth moment estimate for the pair sum

A term in the expansion of k factors involves at most 2k coordinates.
After these coordinates have been fixed, every pair touching a fresh
coordinate still satisfies the row bound. At most (2k)² pairs cost more.
-/
@[expose] public section
namespace Plank.PairBound
open Product

variable {D : Type} {n : Nat}

private theorem plus_le {a b c d : Rat} (ha : a ≤ b) (hc : c ≤ d) : a+c ≤ b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr ha) (Rat.add_le_add_left.mpr hc)

private theorem sum_mono' {A : Type} (xs : List A) {f g : A → Rat}
    (h : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact plus_le (h x (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem sum_const' {A : Type} (xs : List A) :
    (xs.map (fun _ => (1 : Rat))).sum = (xs.length : Rat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add,
      Rat.natCast_ofNat, Rat.add_comm]

private theorem sum_scale' {A : Type} (xs : List A) (f : A → Rat) (c : Rat) :
    (xs.map (fun i => c * f i)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Rat.mul_add]

private theorem sum_swap' {A B : Type} (xs : List A) (ys : List B)
    (f : A → Rat) (g : A → B → Rat) :
    (xs.map (fun x => f x * (ys.map (g x)).sum)).sum =
      (ys.map (fun i => (xs.map (fun x => f x * g x i)).sum)).sum := by
  induction ys with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, Rat.zero_add]
  | cons i ys ih =>
    simp only [List.map_cons, List.sum_cons, Rat.mul_add]
    rw [sum_add xs (fun x => f x * g x i) (fun x => f x * (ys.map (g x)).sum), ih]

private theorem weighted_edges (xs : List (Fin n → D)) (cost : D → D → Rat)
    (f : (Fin n → D) → Rat) :
    (xs.map (fun x => f x * pairSum cost x)).sum =
      ((List.finRange n).map fun i => (((List.finRange n).erase i).map fun j =>
        (xs.map (fun x => f x * cost (x i) (x j))).sum).sum).sum := by
  unfold pairSum
  rw [sum_swap' xs (List.finRange n) f
    (fun x i => (((List.finRange n).erase i).map fun j => cost (x i) (x j)).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sum_swap' xs ((List.finRange n).erase i) f (fun x j => cost (x i) (x j))

private theorem add_exceptions (xs S : List (Fin n)) (f : Fin n → Rat)
    (hn : xs.Nodup) (hlen : xs.length ≤ n) (hs : S.length ≤ 32)
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i ∈ xs, f i ≤ a + b) (h' : ∀ i ∈ xs, i ∉ S → f i ≤ a) :
    (xs.map f).sum ≤ (n : Rat) * a + 32 * b := by
  have aux (ys : List (Fin n)) (hy : ys ⊆ xs) :
      (ys.map f).sum ≤ (ys.length : Rat) * a +
        ((ys.filter (fun i => decide (i ∈ S))).length : Rat) * b := by
    induction ys with
    | nil => simp [Rat.zero_add]
    | cons i ys ih =>
      have hi := hy (by simp : i ∈ i :: ys)
      have ht := ih (fun _ hmem => hy (List.mem_cons_of_mem _ hmem))
      by_cases hm : i ∈ S
      · have := h i hi
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hm,
          ite_true, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
        grind
      · have := h' i hi hm
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false hm,
          Bool.false_eq_true, ite_false, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
        grind
  have hsub : xs.filter (fun i => decide (i ∈ S)) ⊆ S :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hcount := Nat.le_trans ((List.filter_sublist.nodup hn).length_le_of_subset hsub) hs
  have h32 := Rat.natCast_le_natCast.mpr hcount
  rw [Rat.natCast_ofNat] at h32
  exact Rat.le_trans (aux xs (fun _ hi => hi)) (plus_le
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlen) ha)
    (Rat.mul_le_mul_of_nonneg_right h32 hb))

private theorem fresh_mean (us : List D) (cost : D → D → Rat) (hne : us ≠ [])
    {p q R : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrow : ∀ u ∈ us, (us.map (cost u)).sum ≤ p * us.length)
    (hsym : ∀ u v, cost u v = cost v u) (hmax : ∀ u v, cost u v ≤ q)
    (hbudget : (n:Rat) * ((n:Rat) * p) + 32 * (32 * q) ≤ R)
    (g : (Fin n → D) → Rat) (hg : ∀ x, 0 ≤ g x)
    (S : List (Fin n)) (hs : S.length ≤ 32)
    (hf : ∀ j, j ∉ S → ∀ x u, g (update x j u) = g x) :
    ((draws us n).map (fun x => g x * pairSum cost x)).sum ≤
      R * ((draws us n).map g).sum := by
  let xs := draws us n
  let G := (xs.map g).sum
  have hG : 0 ≤ G := sum_nonneg xs g (fun x _ => hg x)
  let I := List.finRange n
  let F := fun (i j : Fin n) => (xs.map fun x => g x * cost (x i) (x j)).sum
  have hnew (i j : Fin n) (hij : i ≠ j) (hj : j ∉ S) : F i j ≤ p * G :=
    weighted_edge us cost i j hne hij hrow g hg (hf j hj)
  have hbound (i j : Fin n) : F i j ≤ q * G := by
    unfold G F
    rw [← sum_scale']
    apply sum_mono'
    intro x _
    rw [Rat.mul_comm q]
    exact Rat.mul_le_mul_of_nonneg_left (hmax _ _) (hg x)
  have hneq (i j : Fin n) (hj : j ∈ I.erase i) : i ≠ j := by
    intro he
    subst j
    exact (List.nodup_finRange n).not_mem_erase hj
  have hlen (i : Fin n) : (I.erase i).length ≤ n :=
    Nat.le_trans List.length_erase_le (Nat.le_of_eq List.length_finRange)
  have hpG := Rat.mul_nonneg hp hG
  have hqG := Rat.mul_nonneg hq hG
  rw [weighted_edges]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hbudget hG)
  rw [Rat.add_mul, Rat.mul_assoc (n:Rat), Rat.mul_assoc (n:Rat), Rat.mul_assoc 32,
    Rat.mul_assoc 32]
  apply add_exceptions I S (fun i => ((I.erase i).map (F i)).sum) (List.nodup_finRange n)
    (Nat.le_of_eq List.length_finRange) hs (Rat.mul_nonneg Rat.natCast_nonneg hpG)
    (Rat.mul_nonneg (by decide) hqG)
  · intro i _
    apply add_exceptions (I.erase i) S (F i) ((List.nodup_finRange n).erase i)
      (hlen i) hs hpG hqG
    · intro j _
      have := hbound i j
      grind
    · intro j hj hj'
      exact hnew i j (hneq i j hj) hj'
  · intro i _ hi
    have hsmall (j : Fin n) (hj : j ∈ I.erase i) : F i j ≤ p * G := by
      have he : F i j = F j i := by
        unfold F
        apply congrArg List.sum
        apply List.map_congr_left
        intro x _
        rw [hsym (x i) (x j)]
      rw [he]
      exact hnew j i (Ne.symm (hneq i j hj)) hi
    have hh := add_exceptions (I.erase i) [] (F i) ((List.nodup_finRange n).erase i)
      (hlen i) (by simp) hpG (Rat.le_refl (a := 0))
      (fun j hj => by rw [Rat.add_zero]; exact hsmall j hj) (fun j hj _ => hsmall j hj)
    simpa only [Rat.mul_zero, Rat.add_zero] using hh

private theorem weighted_moment (us : List D) (cost : D → D → Rat) (hne : us ≠ [])
    {p q R : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hrow : ∀ u ∈ us, (us.map (cost u)).sum ≤ p * us.length)
    (hsym : ∀ u v, cost u v = cost v u) (hmax : ∀ u v, cost u v ≤ q)
    (hc : ∀ u v, 0 ≤ cost u v)
    (hbudget : (n:Rat) * ((n:Rat) * p) + 32 * (32 * q) ≤ R)
    (k : Nat) (g : (Fin n → D) → Rat) (hg : ∀ x, 0 ≤ g x)
    (S : List (Fin n)) (hs : S.length + 2*k ≤ 32)
    (hf : ∀ j, j ∉ S → ∀ x u, g (update x j u) = g x) :
    ((draws us n).map (fun x => g x * pairSum cost x ^ k)).sum ≤
      R^k * ((draws us n).map g).sum := by
  let xs := draws us n
  let I := List.finRange n
  induction k generalizing g S with
  | zero => simp
  | succ k ih =>
    have hnext (i j : Fin n) :
        (xs.map (fun x => (g x * pairSum cost x ^ k) * cost (x i) (x j))).sum ≤
          R^k * (xs.map (fun x => g x * cost (x i) (x j))).sum := by
      have h' := ih (fun x => g x * cost (x i) (x j)) (fun x => Rat.mul_nonneg (hg x) (hc _ _))
        (i :: j :: S) (by simp only [List.length_cons]; omega) (by
          intro l hl x u
          have hi : i ≠ l := by intro e; exact hl (by simp [e])
          have hj : j ≠ l := by intro e; exact hl (by simp [e])
          have hS : l ∉ S := fun h => hl (by simp [h])
          rw [hf l hS x u, update_other x l u hi, update_other x l u hj])
      apply Rat.le_trans _ h'
      apply sum_mono'
      intro x _
      rw [Rat.mul_assoc, Rat.mul_comm (pairSum cost x ^ k), ← Rat.mul_assoc]
      exact Rat.le_refl
    have hmean := fresh_mean us cost hne hp hq hrow hsym hmax hbudget g hg S (by omega) hf
    apply Rat.le_trans _ (show R^k * (xs.map (fun x => g x * pairSum cost x)).sum ≤
        R^(k+1) * (xs.map g).sum by
      rw [Rat.pow_succ, Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_left hmean (Rat.pow_nonneg hR))
    have he : (fun x : Fin n → D => g x * pairSum cost x ^ (k+1)) =
        (fun x => (g x * pairSum cost x ^ k) * pairSum cost x) := by
      funext x
      rw [Rat.pow_succ, Rat.mul_assoc]
    rw [he, weighted_edges, weighted_edges, ← sum_scale']
    apply sum_mono'
    intro i _
    rw [← sum_scale']
    apply sum_mono'
    exact fun j _ => hnext i j

/-- Each of the sixteen edge choices costs at most R on average. -/
theorem moment16 (us : List D) (cost : D → D → Rat) (hne : us ≠ [])
    {p q R : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hrow : ∀ u ∈ us, (us.map (cost u)).sum ≤ p * us.length)
    (hsym : ∀ u v, cost u v = cost v u) (hmax : ∀ u v, cost u v ≤ q)
    (hc : ∀ u v, 0 ≤ cost u v)
    (hbudget : (n:Rat) * ((n:Rat) * p) + 32 * (32 * q) ≤ R) :
    ((draws us n).map (fun x => pairSum cost x ^ 16)).sum ≤
      R^16 * ((draws us n).length : Rat) := by
  have h := weighted_moment us cost hne hp hq hR hrow hsym hmax hc hbudget 16
    (fun _ => 1) (by intro; decide) [] (by simp) (fun _ _ _ _ => rfl)
  simpa only [Rat.one_mul, sum_const'] using h

end Plank.PairBound

