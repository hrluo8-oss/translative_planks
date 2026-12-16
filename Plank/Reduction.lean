module
public import Plank.Certificate
public import Plank.Finite
public import Plank.LocalControl

/-!
# From single and pair estimates to the logarithmic lower bound

This file isolates the local estimates for the finite counting argument. All inputs refer to one or
two directions at a time, or to scalar inequalities. In particular no input
asserts a missed point, a good sample or a bound uniform over n-tuples.
-/
@[expose] public section
namespace Plank

/-- The local inequalities for an arbitrary finite incidence system. -/
structure LocalData {X : Type u} {Dir : Type v} {G : Type w} (P : Params)
    (points : List X) (us : List Dir) (grid : List G) (n A B : Nat)
    (hit wide : Dir → G → X → Bool) (cost : Dir → Dir → Rat) (e : Rat) : Prop where
  nonempty : us ≠ []
  numeric : P.ValidAt n points.length
  positive : 0 < e
  nonnegative : ∀ u ∈ us, ∀ v ∈ us, 0 ≤ cost u v
  pairs : ∀ u ∈ us, 2 * (n:Rat) * n * (us.map (cost u)).sum ≤ e * us.length
  control : LocalControl P points us grid n hit wide cost e
  correlations : SingleTest.Geometry points us grid (signal P hit wide) P.a A B

/-- Uniform failure of coverage from local bounds and a scalar counting inequality. -/
theorem LocalData.obstruction {X : Type u} {Dir : Type v} {G : Type w} {P : Params}
    {points : List X} {us : List Dir} {grid : List G} {n A B : Nat}
    {hit wide : Dir → G → X → Bool} {cost : Dir → Dir → Rat} {e : Rat}
    (h : LocalData P points us grid n A B hit wide cost e)
    (hcost : 2 * witnessCost n grid.length P.minTests A B < B^n) :
    ∃ ω : Fin n → Dir, (∀ i, ω i ∈ us) ∧
      ∀ j : Fin n → G, (∀ i, j i ∈ grid) → ∃ x ∈ points, ∀ i, hit (ω i) (j i) x = false := by
  have hb := PairBound.markov us cost n e h.positive h.nonempty h.nonnegative h.pairs
  exact finite_obstruction (hit := hit) (wide := wide) h.numeric h.nonempty h.correlations
    (PairBound.pairBad cost e) hb
    (fun _ hω he _ hj => h.control.control_of_not_bad hω hj he) hcost

/-- Hit by a closed plank at a grid offset, with one spare unit of scaled width.
Here D is the common denominator of the normal and the point. -/
def gridHit (n s D : Nat) (u : Vec3 Int) (j : Slot n) (x : Vec3 Int) : Bool :=
  let p := (n : Int) * dot u x
  let a := ((j.val : Int) - (n : Int)) * (D : Int)^2
  let r := ((s : Int) + 1) * (D : Int)^2
  decide (a ≤ p + r ∧ p ≤ a + r)

theorem gridHit_false {n s D : Nat} {u x : Vec3 Int} {j : Slot n}
    (h : gridHit n s D u j x = false) :
    Outside ((n:Int) * dot u x) (((j.val:Int) - (n:Int)) * (D:Int)^2)
      (((s:Int)+1) * (D:Int)^2) := by
  unfold gridHit at h
  dsimp only at h
  have := of_decide_eq_false h
  unfold Outside
  omega

/-- An optional integer model at a fixed size. The list of
directions is a reservoir for independent draws with replacement. The input
point list can be any finite multiset in the ball. -/
structure Model (n s : Nat) where
  D : Nat
  pos : 0 < D
  points : List (Vec3 Int)
  ball : ∀ x ∈ points, dot x x ≤ (D:Int)^2
  us : List (Vec3 Int)
  norm : ∀ u ∈ us, dot u u = (D:Int)^2
  P : Params
  A : Nat
  B : Nat
  wide : Vec3 Int → Slot n → Vec3 Int → Bool
  cost : Vec3 Int → Vec3 Int → Rat
  e : Rat
  estimates : LocalData P points us (List.finRange (n+n+1)) n A B (gridHit n s D) wide cost e

theorem Model.certificate {n s : Nat} (m : Model n s)
    (hc : 2 * witnessCost n (n+n+1) m.P.minTests m.A m.B < m.B^n) :
    ∃ u : Fin n → Vec3 Int, GridCertificate n s m.D u := by
  obtain ⟨u,hu,hgap⟩ := m.estimates.obstruction (by simpa only [List.length_finRange] using hc)
  refine ⟨u,m.pos,fun i => m.norm _ (hu i),?_⟩
  intro j
  obtain ⟨x,hx,hh⟩ := hgap j (fun i => List.mem_finRange _)
  exact ⟨x,m.ball x hx,fun i => gridHit_false (hh i)⟩

/-- A sufficient condition using integer models at every large size.
The proof in Plank.Proof uses LocalData.obstruction directly. -/
def HasModels : Prop :=
  ∃ K N : Nat, 0 < K ∧ 0 < N ∧ ∀ n : Nat, N ≤ n →
    ∃ (s : Nat) (m : Model n s), n.log2 ≤ K * s ∧
      2 * witnessCost n (n+n+1) m.P.minTests m.A m.B < m.B^n

theorem integer_gaps_of_models (h : HasModels) : IntegerLogGaps := by
  obtain ⟨K,N,hK,hN,build⟩ := h
  refine ⟨K,N,hK,hN,?_⟩
  intro n hn
  obtain ⟨s,m,hs,hc⟩ := build n hn
  obtain ⟨u,hu⟩ := m.certificate hc
  exact ⟨s,m.D,u,hs,hu⟩

open Std Lean.Grind

/-- Conditional reduction, with the existence of the models explicit. -/
theorem lower_of_models (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (h : HasModels) : LogLowerBound R :=
  lower_of_integer_gaps R (integer_gaps_of_models h)

end Plank
