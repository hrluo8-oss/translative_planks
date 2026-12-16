module
public import Plank.Instance
public import Plank.ProbabilityBounds
import all Plank.Finite
import all Plank.PairBound

/-!
# Counting tuples for which some placement covers the grid

Draw each direction independently, with replacement. We discard two sets of
tuples, each of relative size at most 1/(2T). The first has large pair cost.
The second passes all the tests of some witness. The exceptional set is fixed
before the offsets are chosen.
-/
@[expose] public section
namespace Plank
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

namespace PairBound
open Product

/-- Use a threshold t times the bound on twice the mean pair cost. -/
private theorem count_pairs {D : Type} (us : List D) (cost : D → D → Rat)
    (n t : Nat) (r : Rat) (hr : 0 < r) (hne : us ≠ [])
    (hc : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ cost u v)
    (hrow : ∀ u ∈ us, 2 * (n : Rat) * n * (us.map (cost u)).sum ≤ r * us.length) :
    2 * t * (draws us n).countP (pairBad cost (r * (t : Rat))) ≤ (draws us n).length := by
  have hnon (x : Fin n → D) (hx : x ∈ draws us n) : 0 ≤ pairSum cost x := by
    have hmem := mem_draws.mp hx
    unfold pairSum
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    exact hc _ (hmem i) _ (hmem j)
  have hc' := threshold_count (draws us n) (pairSum cost) (r * (t : Rat)) hnon
  have hmean := mean_bound us cost n r hr hne hrow
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_ofNat, Rat.mul_assoc 2]
  apply Rat.le_of_mul_le_mul_left _ hr
  rw [← Rat.mul_assoc, Rat.mul_comm r 2, Rat.mul_assoc 2 r, ← Rat.mul_assoc r]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc' (by decide)) hmean

end PairBound

open UnionBound Replacement

private theorem union_count {Ω : Type} (xs : List Ω) (p q : Ω → Bool) (t : Nat)
    (hp : 2 * t * xs.countP p ≤ xs.length) (hq : 2 * t * xs.countP q ≤ xs.length) :
    t * xs.countP (fun x => p x || q x) ≤ xs.length := by
  have h := Nat.mul_le_mul_left t (count_or_le xs p q)
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc 2 t] at hp hq
  omega

private theorem many_finite {X D G : Type} {P : Params} {points : List X} {us : List D}
    {grid : List G} {n A B t : Nat} {hit wide : D → G → X → Bool}
    {cost : D → D → Rat} {e : Rat}
    (h : LocalData P points us grid n A B hit wide cost e) (hb : 0 < B)
    (hpairs : 2 * t * (Product.draws us n).countP (PairBound.pairBad cost e)
      ≤ (Product.draws us n).length)
    (hcost : 2 * t * witnessCost n grid.length P.minTests A B ≤ B^n) :
    ∃ bad : (Fin n → D) → Bool,
      t * (Product.draws us n).countP bad ≤ (Product.draws us n).length ∧
      ∀ ω ∈ Product.draws us n, bad ω = false →
        ∀ j : Fin n → G, (∀ i, j i ∈ grid) →
          ∃ x ∈ points, ∀ i, hit (ω i) (j i) x = false := by
  let xs := Product.draws us n
  let ws := witnesses (List.finRange n) grid P.minTests
  let tests := testsFor (n := n) P points grid hit wide
  have bound (w : Witness (Fin n) G) (hw : w ∈ ws) :
      (tests w).length ≤ n ∧ ConditionalBound xs A B (tests w) := by
    obtain ⟨c,U⟩ := w
    obtain ⟨hs,_,_,hc⟩ := mem_witnesses.mp hw
    have hd : ∀ i ∈ U, i ∉ c.map Prod.fst := by
      intro i hi hi'
      obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hi'
      exact (hc s hs').2.2 hi
    have hf := Independent.fiber_bound (U := U) (code := c) (28*P.k) hit wide h.correlations
      (hs.nodup (List.nodup_finRange n)) hd
    dsimp only [tests, testsFor]
    constructor
    · rw [Encoding.tests_length]
      simpa only [List.length_finRange] using hs.length_le
    · exact conditional_of_fibers hf
  have hw : 2 * t * xs.countP (anyWitness ws tests) ≤ xs.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hb : 0 < B^n)
    calc
      _ = 2 * t * (B^n * xs.countP (anyWitness ws tests)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (B^n), Nat.mul_assoc]
      _ ≤ 2 * t * (totalCost ws tests A B n * xs.length) :=
        Nat.mul_le_mul_left _ (witness_union_bound bound)
      _ = 2 * t * totalCost ws tests A B n * xs.length := (Nat.mul_assoc _ _ _).symm
      _ ≤ B^n * xs.length := Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.mul_le_mul_left _ (actual_cost_le P points grid hit wide n A B)) hcost)
  refine ⟨fun ω => PairBound.pairBad cost e ω || anyWitness ws tests ω,
    union_count xs _ _ t hpairs hw, ?_⟩
  intro ω hω hbad j hj
  obtain ⟨hp,hn⟩ := Bool.or_eq_false_iff.mp hbad
  have hnone : ∀ w ∈ ws, passes (tests w) ω = false := by
    simpa only [anyWitness, List.any_eq_false, Bool.not_eq_true] using hn
  have ctrl := h.control.control_of_not_bad hω hj hp
  apply Classical.byContradiction
  intro hh
  have cover : ∀ x ∈ points, ∃ i, hit (ω i) (j i) x = true := by
    intro x hx
    apply Classical.byContradiction
    intro h'
    exact hh ⟨x,hx,fun i => Bool.eq_false_iff.mpr (fun hi => h' ⟨i,hi⟩)⟩
  obtain ⟨w,hm,hy⟩ := witness_of_cover (hit := hit) (wide := wide) (points := points)
    (grid := grid) h.numeric ω j hj ctrl cover
  exact Bool.false_ne_true ((hnone w hm).symm.trans hy)

open Lattice Scale Shells

/-- Outside a fraction at most 1/T, every placement misses a lattice point. -/
theorem many_gaps (s : Nat) (m : Mesh (n s) s (J s)) :
    ∃ bad : (Fin (n s) → Point) → Bool,
      T s * (Product.draws (grid (n s)) (n s)).countP bad ≤ (Product.draws (grid (n s)) (n s)).length ∧
      ∀ ω ∈ Product.draws (grid (n s)) (n s), bad ω = false →
        ∀ j : Fin (n s) → Slot (n s), ∃ x ∈ box m.Q,
          ∀ i, slab (m.u (ω i)) (4*(m.D:Rat)*slotValue (j i)) m.r x = false := by
  obtain ⟨p⟩ := Cloud.exists_cloud m.Q
  have h := Rows.localData s p.points (List.finRange (n s + n s + 1)) m.hit m.wide
    (p.nonempty m.Q_pos)
    (fun c _ g _ => m.nested c g)
    (fun _ hc g _ => m.average p hc g)
    (fun _ hc g _ => m.mass p hc g)
    (fun _ hc _ hv g _ l _ => m.overlap p hc hv g l)
    (fun _ hc _ hv g _ l _ => m.correlation p hc hv g l)
  have hpairs := PairBound.count_pairs (grid (n s)) (Rows.cost s) (n s) (T s)
    ((T s:Rat)^299) (Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s)))
    h.nonempty h.nonnegative (Rows.cost_budget_many s)
  rw [← Rat.pow_succ] at hpairs
  obtain ⟨bad,hbad,ok⟩ := many_finite h (Nat.pow_pos (T_pos s)) hpairs (by
    rw [List.length_finRange]
    exact Scale.counting_many s p.points.length)
  refine ⟨bad,hbad,?_⟩
  intro ω hω hb j
  obtain ⟨x,hx,hh⟩ := ok ω hω hb j (fun i => List.mem_finRange _)
  exact ⟨x,p.subset x hx,hh⟩

/-- Convert the missed lattice points to rational points of the closed unit ball. -/
theorem many_grid_gaps (s : Nat) (m : Mesh (n s) s (J s)) :
    ∃ bad : (Fin (n s) → Point) → Bool,
      T s * (Product.draws (grid (n s)) (n s)).countP bad ≤ (Product.draws (grid (n s)) (n s)).length ∧
      ∀ ω ∈ Product.draws (grid (n s)) (n s), bad ω = false →
        GridGap (fun i => m.u (ω i)) (s:Rat) := by
  obtain ⟨bad,hbad,ok⟩ := many_gaps s m
  refine ⟨bad,hbad,?_⟩
  intro ω hω hb j
  obtain ⟨x,hx,hh⟩ := ok ω hω hb j
  exact ⟨Mesh.point m.Q x, Mesh.point_ball m.Q_pos hx,
    fun i => m.outside_of_miss (n_pos s) (hh i)⟩

end Plank
