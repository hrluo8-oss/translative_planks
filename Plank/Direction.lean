module
public import Std

/-!
# A fixed test detects few directions

Directions form a finite list, with repetitions allowed. Points carry a positive
normalized mean. The input from geometry is a majorant for pair correlations,
uniform over the shifts. The conclusion bounds the number of directions for
which *some* shift correlates with the test. No factor for the grid size occurs.
-/

public section

namespace Plank.Direction

open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {X : Type u} {U : Type v} {A : Type w}
variable {R : Type r} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A normalized positive linear average of functions on the point space. -/
structure Mean (X : Type u) (R : Type r) [CommRing R] [LE R] where
  avg : (X → R) → R
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ c f, avg (fun x => c * f x) = c * avg f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → avg f ≤ avg g

/-- The mean of the pointwise product. -/
def Mean.pair (M : Mean X R) (f g : X → R) : R :=
  M.avg fun x => f x * g x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Mean.pair_comm (M : Mean X R) (f g : X → R) : M.pair f g = M.pair g f := by
  unfold pair
  exact congrArg M.avg (funext fun x => CommSemiring.mul_comm (f x) (g x))

/-- If a bounded test has correlation at least t with F, the second moment
of F is at least t². The pointwise estimate completes the square. -/
theorem Mean.second_moment (M : Mean X R) (F H : X → R) {t : R}
    (hH : ∀ x, -1 ≤ H x ∧ H x ≤ 1)
    (ht : 0 ≤ t) (hc : t ≤ M.pair F H) : t * t ≤ M.pair F F := by
  have pointwise (x : X) : (t + t) * (F x * H x) ≤ F x * F x + t * t := by
    obtain ⟨hl, hu⟩ := hH x
    have hsq := OrderedRing.sq_nonneg (a := F x - t * H x)
    have hprod := OrderedRing.mul_nonneg
      (show 0 ≤ 1 - H x by grind) (show 0 ≤ 1 + H x by grind)
    have hrest := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht ht) hprod
    grind
  have h := M.mono (f := fun x => (t + t) * (F x * H x))
    (g := fun x => F x * F x + t * t) pointwise
  rw [M.scale, M.add, M.const] at h
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ t + t by grind)
  unfold pair at hm ⊢
  grind

/-- Unnormalized sum, counting repetitions. -/
def total (us : List U) (f : U → R) : R := (us.map f).sum

omit [LawfulOrderLT R] in
private theorem total_mono {us : List U} {f g : U → R}
    (h : ∀ u ∈ us, f u ≤ g u) : total us f ≤ total us g := by
  induction us with
  | nil => exact Std.le_refl _
  | cons u us ih =>
    exact OrderedAdd.add_le_add (h u List.mem_cons_self)
      (ih fun v hv => h v (List.mem_cons_of_mem u hv))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_const (us : List U) (c : R) :
    total us (fun _ => c) = (us.length : R) * c := by
  induction us with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons u us ih =>
    change c + total us (fun _ => c) = _
    rw [ih, List.length_cons, Semiring.natCast_succ]
    grind

omit [LawfulOrderLT R] in
private theorem total_sublist {vs us : List U} {f : U → R}
    (hs : vs.Sublist us) (h : ∀ u ∈ us, 0 ≤ f u) : total vs f ≤ total us f := by
  induction hs with
  | slnil => exact Std.le_refl _
  | cons u _ ih =>
    have h1 := h u List.mem_cons_self
    have h2 := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simpa only [total, List.map_cons, List.sum_cons, AddCommMonoid.zero_add] using
      OrderedAdd.add_le_add h1 h2
  | cons_cons u _ ih =>
    exact OrderedAdd.add_le_add (Std.le_refl (f u))
      (ih fun v hv => h v (List.mem_cons_of_mem u hv))

/-- Uniform point sampling, with q chosen to be the reciprocal of the list length.
The normalization hypothesis avoids requiring division in the coefficient ring. -/
def Mean.ofList (xs : List X) (q : R) (hq : 0 ≤ q) (hnorm : q * (xs.length : R) = 1) :
    Mean X R where
  avg f := q * total xs f
  const c := by rw [total_const, ← Semiring.mul_assoc, hnorm, Semiring.one_mul]
  add f g := by
    have hadd (ys : List X) :
        total ys (fun x => f x + g x) = total ys f + total ys g := by
      induction ys with
      | nil => simp [total, AddCommMonoid.zero_add]
      | cons x ys ih =>
        change f x + g x + total ys (fun y => f y + g y) =
          f x + total ys f + (g x + total ys g)
        rw [ih]
        grind
    rw [hadd, Semiring.left_distrib]
  scale c f := by
    have hscale (ys : List X) : total ys (fun x => c * f x) = c * total ys f := by
      induction ys with
      | nil => simp [total, Semiring.mul_zero]
      | cons x ys ih =>
        change c * f x + total ys (fun y => c * f y) = c * (f x + total ys f)
        rw [ih, Semiring.left_distrib]
    rw [hscale]
    grind
  mono h := OrderedRing.mul_le_mul_of_nonneg_left (total_mono fun x _ => h x) hq

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Mean.pair_total (M : Mean X R) (us : List U) (D : U → X → R) (H : X → R) :
    M.pair (fun x => total us (fun u => D u x)) H =
    total us (fun u => M.pair (D u) H) := by
  induction us with
  | nil => simp [pair, total, Semiring.zero_mul, M.const]
  | cons u us ih =>
    unfold pair total at *
    simp only [List.map_cons, List.sum_cons, Semiring.right_distrib, M.add, ih]

/-- For a list of successful directions, a row sum bound on their correlations
bounds the list size. The same shift must be used for a given direction throughout. -/
theorem test_bound (M : Mean X R) (us : List U) (D : U → X → R) (H : X → R)
    {δ K : R} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hH : ∀ x, -1 ≤ H x ∧ H x ≤ 1)
    (hsuccess : ∀ u ∈ us, δ ≤ M.pair (D u) H)
    (hrow : ∀ u ∈ us, total us (fun v => M.pair (D u) (D v)) ≤ K) :
    (us.length : R) * (δ * δ) ≤ K := by
  let F := fun x => total us (fun u => D u x)
  have hlower : (us.length : R) * δ ≤ M.pair F H := by
    unfold F
    rw [M.pair_total, ← total_const us δ]
    exact total_mono hsuccess
  have hupper : M.pair F F ≤ (us.length : R) * K := by
    rw [← total_const us K, show M.pair F F = total us (fun u => M.pair (D u) F)
      from M.pair_total us D F]
    apply total_mono
    intro u hu
    rw [M.pair_comm]
    unfold F
    rw [M.pair_total]
    exact Std.le_trans (total_mono (fun v _ => Std.le_of_eq (M.pair_comm (D v) (D u))))
      (hrow u hu)
  have h := Std.le_trans
    (M.second_moment F H hH (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg hδ) hlower)
    hupper
  by_cases hlen : us.length = 0
  · rw [hlen, Semiring.natCast_zero, Semiring.zero_mul]
    exact hK
  · apply Std.not_lt.mp
    intro hlt
    have h' := OrderedRing.mul_lt_mul_of_pos_left hlt
      (OrderedRing.pos_natCast_of_pos (R := R) us.length (by omega))
    grind

variable [DecidableLE R]

/-- Keep each direction for which at least one shift reaches the threshold. -/
def detected (M : Mean X R) (us : List U) (grid : List A) (D : U → A → X → R)
    (H : X → R) (δ : R) : List U :=
  us.filter fun u => grid.any fun a => decide (δ ≤ M.pair (D u a) H)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mem_detected {M : Mean X R} {us : List U} {grid : List A} {D : U → A → X → R}
    {H : X → R} {δ : R} {u : U} :
    u ∈ detected M us grid D H δ ↔ u ∈ us ∧ ∃ a ∈ grid, δ ≤ M.pair (D u a) H := by
  simp [detected, List.mem_filter, List.any_eq_true]

/-- The finite direction estimate. If B majorizes each pair correlation uniformly
over both offsets and each row has average at most K, then the fraction of
detected directions times δ² is at most K. The conclusion is cross-multiplied
so it also makes sense for an empty list or an empty grid. -/
theorem grid_bound (M : Mean X R) (us : List U) (grid : List A)
    (D : U → A → X → R) (H : X → R) (B : U → U → R) {δ K : R}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hH : ∀ x, -1 ≤ H x ∧ H x ≤ 1)
    (hB : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ B u v)
    (hc : ∀ u ∈ us, ∀ v ∈ us, ∀ a ∈ grid, ∀ b ∈ grid,
      M.pair (D u a) (D v b) ≤ B u v)
    (hrow : ∀ u ∈ us, total us (B u) ≤ (us.length : R) * K) :
    ((detected M us grid D H δ).length : R) * (δ * δ) ≤ (us.length : R) * K := by
  have hsize : 0 ≤ (us.length : R) * K :=
    OrderedRing.mul_nonneg OrderedRing.natCast_nonneg hK
  by_cases hg : grid = []
  · have hnone : detected M us grid D H δ = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨a, ha, _⟩ := (mem_detected.mp hu).2
      simp [hg] at ha
    rw [hnone, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
    exact hsize
  let score := fun u a => M.pair (D u a) H
  let best := fun u => List.maxOn (score u) grid hg
  have hb (u : U) : best u ∈ grid := List.maxOn_mem
  have hs : (detected M us grid D H δ).Sublist us := List.filter_sublist
  apply test_bound M _ (fun u => D u (best u)) H hδ hsize hH
  · intro u hu
    exact (List.le_apply_maxOn_iff (f := score u) hg).mpr (mem_detected.mp hu).2
  · intro u hu
    have hu' := hs.subset hu
    refine Std.le_trans ?_ (hrow u hu')
    refine Std.le_trans ?_ (total_sublist hs (hB u hu'))
    exact total_mono fun v hv => hc u hu' v (hs.subset hv) _ (hb u) _ (hb v)

end Plank.Direction
