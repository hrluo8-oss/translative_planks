module
public import Plank.Comparison
public import Plank.PairBound

/-!
# From single directions and pairs to all placements

The bounds in LocalControl are uniform in the offsets of just one or two
planks. Once the sum of the pair costs is small, the same draw satisfies
the comparison hypotheses for every grid assignment.
-/

@[expose] public section

namespace Plank

open Sampling

variable {D : Type u} {G : Type v} {X : Type w}

/-- The signed contribution of a fixed direction and grid offset at a point. -/
def signal (P : Params) (hit wide : D → G → X → Bool) (u : D) (g : G) (x : X) : Rat :=
  Replacement.I (hit u g x) - P.β * Replacement.I (wide u g x)

/-- No joint placement is needed in the hypotheses. The overlap bound is
for an ordered pair and already includes division by the squared threshold. -/
structure LocalControl (P : Params) (points : List X) (us : List D) (grid : List G)
    (n : Nat) (hit wide : D → G → X → Bool) (cost : D → D → Rat) (e : Rat) : Prop where
  nested : ∀ u ∈ us, ∀ g ∈ grid, ∀ x, hit u g x = true → wide u g x = true
  average : ∀ u ∈ us, ∀ g ∈ grid, n * points.countP (wide u g) ≤ points.length * P.L
  mass : ∀ u ∈ us, ∀ g ∈ grid,
    (points.map (fun x => (signal P hit wide u g x).abs)).sum ≤ P.K
  overlap : ∀ u ∈ us, ∀ v ∈ us, ∀ g ∈ grid, ∀ h ∈ grid,
    oscillation points (signal P hit wide u g) (fun x (_ : Unit) => wide v h x) () ^ 2 /
      P.t ^ 2 ≤ cost u v
  budget : ∀ s : Nat, P.gap - (n : Rat) * P.τ < P.K * (s : Rat) →
    p * (s : Rat) + (n : Rat) * P.β + e ≤ (s : Rat) / 11

namespace LocalControl

variable {α : Type z}

/-- Count incidences once by point and once by plank. -/
theorem count_incidence (points : List X) (indices : List α) (wide : X → α → Bool) :
    (points.map (fun x => indices.countP (wide x))).sum =
      (indices.map (fun i => points.countP (fun x => wide x i))).sum := by
  induction indices with
  | nil =>
    induction points with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.countP_nil, Nat.zero_add, ih]
      rfl
  | cons i indices ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction points with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      omega

private theorem scaled_sum_le (xs : List α) (f : α → Nat) {n N : Nat}
    (h : ∀ i, n * f i ≤ N) :
    n * (xs.map f).sum ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul,
      Nat.add_comm (xs.length * N)]
    exact Nat.add_le_add (h i) ih

private theorem sum_div_le (xs : List α) {f g : α → Rat} {t : Rat}
    (h : ∀ i, f i / t ≤ g i) :
    (xs.map f).sum / t ≤ (xs.map g).sum := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.sum_nil, Rat.div_def, Rat.zero_mul]
    exact Rat.le_refl
  | cons i xs ih =>
    simpa only [List.map_cons, List.sum_cons, Rat.div_def, Rat.add_mul] using
      Lean.Grind.OrderedAdd.add_le_add (h i) ih

private theorem sum_le (xs : List α) {f g : α → Rat} (h : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih => exact Lean.Grind.OrderedAdd.add_le_add (h i) ih

variable {P : Params} {points : List X} {us : List D} {grid : List G} {n : Nat}
    {hit wide : D → G → X → Bool} {cost : D → D → Rat} {e : Rat}
    {ω : Fin n → D} {j : Fin n → G}

/-- On any draw with a small pair sum, the comparison applies for any
choice of the offsets, including one made after seeing the draw. -/
theorem control (hc : LocalControl P points us grid n hit wide cost e)
    (hω : ω ∈ Product.draws us n) (hj : ∀ i, j i ∈ grid)
    (he : PairBound.pairSum cost ω ≤ e) :
    Control P points (List.finRange n) (fun x i => hit (ω i) (j i) x)
      (fun x i => wide (ω i) (j i) x) := by
  have hu := Product.mem_draws.mp hω
  refine ⟨fun x i => hc.nested _ (hu i) _ (hj i) x, ?_,
    fun i _ => hc.mass _ (hu i) _ (hj i), ?_⟩
  · rw [count_incidence]
    by_cases h : n = 0
    · subst n
      simp
    · have htotal := scaled_sum_le (List.finRange n)
        (fun i => points.countP (wide (ω i) (j i)))
        (fun i => hc.average _ (hu i) _ (hj i))
      rw [List.length_finRange] at htotal
      exact Nat.le_of_mul_le_mul_left htotal (Nat.pos_of_ne_zero h)
  · intro s hs
    rw [List.length_finRange] at hs ⊢
    refine Rat.le_trans ?_ (hc.budget s hs)
    refine Lean.Grind.OrderedAdd.add_le_add Rat.le_refl (Rat.le_trans ?_ he)
    unfold PairBound.pairSum
    apply sum_le
    intro i
    unfold pairCost
    apply sum_div_le
    intro k
    exact hc.overlap _ (hu i) _ (hu k) _ (hj i) _ (hj k)

/-- The same conclusion in the Boolean form used by the union bound. -/
theorem control_of_not_bad (hc : LocalControl P points us grid n hit wide cost e)
    (hω : ω ∈ Product.draws us n) (hj : ∀ i, j i ∈ grid)
    (hb : PairBound.pairBad cost e ω = false) :
    Control P points (List.finRange n) (fun x i => hit (ω i) (j i) x)
      (fun x i => wide (ω i) (j i) x) :=
  hc.control hω hj (Std.not_lt.mp (of_decide_eq_false hb))

end LocalControl
end Plank
