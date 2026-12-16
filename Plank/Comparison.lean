module

public import Plank.Baseline
public import Plank.Budget
public import Plank.Extraction
public import Plank.Replacement

/-!
# Finite comparison for arbitrary incidences

The inputs are deterministic incidence bounds. No random sample and no
deletion set is supplied. All masses are sums over a list of points, so
they need not be divided by its length. Here a is the threshold for the
test after normalizing H to have absolute value at most one.
-/
@[expose] public section
namespace Plank
open Sampling Replacement Variance

/-- Parameters shared by all offset assignments at a fixed size. -/
structure Params where
  β : Rat
  k : Nat
  L : Nat
  a : Rat
  t : Rat
  τ : Rat
  gap : Rat
  K : Rat
  minTests : Nat

/-- Numerical conditions used in the comparison. The last line rounds
the guaranteed number of tested indices down to an integer. -/
structure Params.ValidAt (P : Params) (n size : Nat) : Prop where
  prob : 0 ≤ P.β ∧ P.β ≤ 1
  mass : 0 ≤ P.K
  cost : 0 ≤ P.τ
  tail : 0 < P.t
  base : P.gap < (size:Rat) * (1-P.β)^P.L
  margin : 2^(28*P.k) * (P.a + P.t) + (1/2:Rat)^P.k * P.K ≤ P.τ
  many : 11 * P.K * (P.minTests : Rat) ≤ 10 * (P.gap - (n:Rat)*P.τ)

variable {X : Type v} {α : Type u} [DecidableEq α]

def diff (P : Params) (hit wide : X → α → Bool) : α → X → Rat :=
  D (fun _ => P.β) hit wide

def changes (P : Params) (points : List X) (hit wide : X → α → Bool) (i : α) : α → Rat :=
  oscillation points (diff P hit wide i) wide

/-- Inputs for one placement. The budget uses one sum over all ordered
pairs of distinct indices. Its only dependence on the survivors is their size. -/
structure Control (P : Params) (points : List X) (full : List α)
    (hit wide : X → α → Bool) : Prop where
  nested : ∀ x i, hit x i = true → wide x i = true
  average : (points.map (fun x => full.countP (wide x))).sum ≤ points.length * P.L
  mass : ∀ i ∈ full, (points.map (fun x => (diff P hit wide i x).abs)).sum ≤ P.K
  budget : ∀ s : Nat, P.gap - (full.length:Rat)*P.τ < P.K*(s:Rat) →
    p * (s:Rat) + (full.length:Rat) * P.β +
      (full.map (pairCost full (changes P points hit wide) P.t)).sum ≤ (s:Rat)/11

def score (P : Params) (points : List X) (hit wide : X → α → Bool)
    (S : List α) (i : α) : List α → Rat :=
  Y (28*P.k) points (diff P hit wide i) (fun j => decide (j ∈ S)) hit wide

private theorem le_abs_aux (z : Rat) : z ≤ z.abs := by
  rcases Rat.le_total (a:=0) (b:=z) with h|h
  · rw [Rat.abs_of_nonneg h]; exact Rat.le_refl
  · rw [Rat.abs_of_nonpos h]; grind

variable {P : Params} {points : List X} {full : List α} {hit wide : X → α → Bool}

/-- A cover forces a short sample A and many disjoint indices U passing
the same test. The returned set S labels the members of A as narrow or wide. -/
theorem cover_forces_sample (hn : full.Nodup)
    (hp : P.ValidAt full.length points.length) (hc : Control P points full hit wide)
    (hcover : ∀ x ∈ points, ∃ i ∈ full, hit x i = true) :
    ∃ S A U : List α, S.Sublist full ∧
      GoodSample.Good full S (fun B i => decide (score P points hit wide S i B < P.a)) A U ∧
      (∀ i ∈ U, P.a ≤ score P points hit wide S i A) ∧ P.minTests ≤ U.length := by
  let β := fun _ : α => P.β
  let F := Ψ points β hit wide full
  let pr := fun S : List α => retain (fun i => decide (i ∈ S)) β
  have hb : Valid β full := fun _ _ => hp.prob
  obtain ⟨hb0,hb1⟩ := hp.prob
  have hgap : P.gap < F [] - F full := by
    unfold F β
    rw [Ψ_full_eq_zero _ _ _ _ _ hcover, show ∀ z : Rat, z-0=z from by intro z; grind, Ψ_empty]
    exact Std.lt_of_lt_of_le hp.base (Baseline.jensen (by grind) (by grind)
      points (fun x => full.countP (wide x)) P.L hc.average)
  have hstep (T : List α) (hs : T.Sublist full) (i : α) (hi : i ∈ T) :
      F (T.erase i) - F T ≤ P.K :=
    Rat.le_trans (Ψ_erase_le points hit wide hb hn hs hi) (hc.mass i (hs.subset hi))
  have hest (S : List α) (hs : S.Sublist full)
      (hsz : P.gap - (full.length:Rat)*P.τ < P.K*(S.length:Rat)) :
      Extraction.Estimates F full S (2^(28*P.k)) ((1/2:Rat)^P.k * P.K) P.t
        (pr S) (score P points hit wide S) (changes P points hit wide) := by
    refine ⟨retain_valid _ hb, ?_, ?_, sampling_budget hb0 hp.tail hn hs (hc.budget _ hsz)⟩
    · intro i hi
      have hbi : Valid β (full.erase i) := fun j _ => hp.prob
      have h := Y_bias_bound P.k points (diff P hit wide i)
        (fun j => decide (j ∈ S)) hit wide (full.erase i) hbi
      have h' := Rat.le_trans (le_abs_aux _) (Rat.le_trans h
        (Rat.mul_le_mul_of_nonneg_left (hc.mass i (hs.subset hi))
          (Rat.pow_nonneg (by grind))))
      unfold F
      rw [Ψ_erase_target points β hit wide hn hs hi]
      unfold score pr diff
      unfold diff at h'
      unfold β at h' ⊢
      grind
    · intro i _
      exact Y_bounded _ _ _ _ _ _ _ hc.nested
  obtain ⟨S,A,U,hs,_,_,_,_,good,hpass,hlen⟩ :=
    Extraction.extract F hn hp.mass hp.cost (Rat.pow_pos (by grind)) hp.tail
      hgap hstep hp.margin hest
  refine ⟨S,A,U,hs,good,hpass,?_⟩
  by_cases h : P.minTests ≤ U.length
  · exact h
  have hu := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_of_not_le h))
  have hk : 0 ≤ 11 * P.K := Rat.mul_nonneg (by grind) hp.mass
  have hv := Rat.mul_le_mul_of_nonneg_left hu hk
  have := hp.many
  grind

end Plank
