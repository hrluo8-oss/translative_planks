module
public import Plank.MomentBounds
public import Plank.Moments
public import Plank.Many
import all Plank.Many
import all Plank.PairBound

/-!
# Inverse square failure probability

Combine the sixteenth moment bound for the pair sum with the witness
count. Each exceptional set has relative size at most 1/(2 n²).
-/
@[expose] public section
namespace Plank
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096

namespace PairBound

private theorem pow_monotone' {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    a^k ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem tail_count {X : Type} (xs : List X) (f : X → Rat) {e R : Rat} (t : Nat)
    (hf : ∀ x, 0 ≤ f x) (he : 0 ≤ e) (hR : 0 < R)
    (hm : (xs.map (fun x => f x ^ 16)).sum ≤ R^16 * (xs.length : Rat))
    (ht : (t:Rat) * R^16 ≤ e^16) :
    t * xs.countP (fun x => decide (e < f x)) ≤ xs.length := by
  have step (ys : List X) :
      e^16 * (ys.countP (fun x => decide (e < f x)) : Rat) ≤
        (ys.map (fun x => f x ^ 16)).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, Rat.natCast_add]
      by_cases h : e < f x
      · simp only [decide_eq_true h, ite_true, Rat.natCast_ofNat]
        have := pow_monotone' he (Rat.le_of_lt h) 16
        grind
      · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Rat.natCast_ofNat]
        have := Rat.pow_nonneg (n := 16) (hf x)
        grind
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n := 16) hR)
  rw [← Rat.mul_assoc, Rat.mul_comm (R^16)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ht Rat.natCast_nonneg)
    (Rat.le_trans (step xs) hm)

open Product Scale Shells

theorem exceptional_pairs (s : Nat) (hne : grid (n s) ≠ []) :
    2 * (n s)^2 * (draws (grid (n s)) (n s)).countP (pairBad (Rows.cost s) ((T s:Rat)^300)) ≤
      (draws (grid (n s)) (n s)).length := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hc (u v : Point) := Rat.le_of_lt (Rows.cost_pos s u v)
  have hm := moment16 (grid (n s)) (Rows.cost s) hne (Rows.strong_p_nonneg s)
    (Rat.pow_nonneg (n := 224) (Rat.le_of_lt ht)) (Rat.pow_nonneg (n := 227) (Rat.le_of_lt ht))
    (Rows.strong_row s) (Rows.cost_symm s) (Rows.cost_upper s) hc (Rows.strong_budget s)
  refine tail_count _ (pairSum (Rows.cost s)) (e := (T s:Rat)^300) (2 * (n s)^2) ?_
    (Rat.pow_nonneg (Rat.le_of_lt ht)) (Rat.pow_pos ht) hm ?_
  · intro x
    unfold pairSum
    exact sum_nonneg _ _ (fun i _ => sum_nonneg _ _ (fun j _ => hc (x i) (x j)))
  · rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    exact Rows.tail_budget s

end PairBound

open Lattice Scale Shells

/-- Except for at most a fraction 1/n² of all ordered samples, every grid
placement leaves a rational witness in the closed unit ball. -/
theorem many_grid_gaps_strong (s : Nat) (m : Mesh (n s) s (J s)) :
    ∃ bad : (Fin (n s) → Point) → Bool,
      (n s)^2 * (Product.draws (grid (n s)) (n s)).countP bad ≤
        (Product.draws (grid (n s)) (n s)).length ∧
      ∀ ω ∈ Product.draws (grid (n s)) (n s), bad ω = false →
        GridGap (fun i => m.u (ω i)) (s:Rat) := by
  obtain ⟨p⟩ := Cloud.exists_cloud m.Q
  have h := Rows.localData s p.points (List.finRange (n s + n s + 1)) m.hit m.wide
    (p.nonempty m.Q_pos)
    (fun c _ g _ => m.nested c g)
    (fun _ hc g _ => m.average p hc g)
    (fun _ hc g _ => m.mass p hc g)
    (fun _ hc _ hv g _ l _ => m.overlap p hc hv g l)
    (fun _ hc _ hv g _ l _ => m.correlation p hc hv g l)
  obtain ⟨bad,hbad,ok⟩ := many_finite h (Nat.pow_pos (T_pos s))
    (PairBound.exceptional_pairs s h.nonempty) (by
      rw [List.length_finRange]
      exact Scale.counting_strong s p.points.length)
  refine ⟨bad,hbad,?_⟩
  intro ω hω hb j
  obtain ⟨x,hx,hh⟩ := ok ω hω hb j (fun i => List.mem_finRange _)
  exact ⟨Mesh.point m.Q x, Mesh.point_ball m.Q_pos (p.subset x hx),
    fun i => m.outside_of_miss (n_pos s) (hh i)⟩

end Plank

