module
public import Std

/-!
# Finite offset reduction in dimension three

No measure theory is needed for this part. Coordinates are in a linearly
ordered commutative ring. For the intended application they are real.
Offsets and radii in the finite test are multiplied by n, so its grid
consists of the integers from -n to n. All inequalities for avoidance
are strict because the planks are closed.
-/

@[expose] public section
namespace Plank

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- Coordinates in an orthonormal basis. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

def dot (u v : Vec3 R) : R := u.x*v.x + u.y*v.y + u.z*v.z

def InBall (x : Vec3 R) : Prop := dot x x ≤ 1
def UnitVec (u : Vec3 R) : Prop := dot u u = 1

/-- The condition |p - a| > r, with no absolute-value typeclass. -/
def Outside (p a r : R) : Prop := p + r < a ∨ a + r < p

theorem dot_bounds {u x : Vec3 R} (hu : UnitVec u) (hx : InBall x) :
    -1 ≤ dot u x ∧ dot u x ≤ 1 := by
  unfold UnitVec dot at hu
  unfold InBall dot at hx
  unfold dot
  constructor
  · have := OrderedRing.sq_nonneg (a := u.x + x.x)
    have := OrderedRing.sq_nonneg (a := u.y + x.y)
    have := OrderedRing.sq_nonneg (a := u.z + x.z)
    grind
  · have := OrderedRing.sq_nonneg (a := u.x - x.x)
    have := OrderedRing.sq_nonneg (a := u.y - x.y)
    have := OrderedRing.sq_nonneg (a := u.z - x.z)
    grind

/-- A point in [0,m] is less than or equal to one unit to the right
of some integer in {0,...,m}. No floor function is needed. -/
theorem round_down (m : Nat) (p : R) (hl : 0 ≤ p) (hr : p ≤ (m : R)) :
    ∃ j : Nat, j ≤ m ∧ (j : R) ≤ p ∧ p ≤ (j : R) + 1 := by
  induction m with
  | zero =>
    exact ⟨0, Nat.le_refl _, by rw [Semiring.natCast_zero]; grind⟩
  | succ m ih =>
    by_cases h : p ≤ (m : R)
    · obtain ⟨j,hj,hp⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, hp⟩
    · rw [Semiring.natCast_succ] at hr
      exact ⟨m, Nat.le_succ _, by grind⟩

abbrev Slot (n : Nat) := Fin (n+n+1)

def slotValue {n : Nat} (j : Slot n) : R := (j.val : R) - (n : R)

/-- Round a single offset before the uncovered point is chosen.
The same grid slot works for every possible projection in [-n,n]. -/
theorem choose_slot (n : Nat) (a r : R) :
    ∃ j : Slot n, ∀ p : R, -(n : R) ≤ p → p ≤ (n : R) →
      Outside p (slotValue j) (r+1) → Outside p a r := by
  have nonneg : 0 ≤ (n:R) := OrderedRing.natCast_nonneg
  by_cases ha : a < -(n : R)
  · refine ⟨⟨0,by omega⟩, ?_⟩
    intro p hp hq h
    unfold Outside slotValue at h
    simp only [Semiring.natCast_zero] at h
    unfold Outside
    by_cases hr : r < 0 <;> grind
  by_cases hb : (n:R) < a
  · refine ⟨⟨n+n,by omega⟩, ?_⟩
    intro p hp hq h
    unfold Outside slotValue at h
    simp only [Semiring.natCast_add] at h
    unfold Outside
    by_cases hr : r < 0 <;> grind
  have hl : 0 ≤ a + (n:R) := by grind
  have hr : a + (n:R) ≤ ((n+n : Nat):R) := by
    rw [Semiring.natCast_add]
    grind
  obtain ⟨j,hj,hj₁,hj₂⟩ := round_down (n+n) _ hl hr
  refine ⟨⟨j,by omega⟩, ?_⟩
  intro p hp hq h
  change Outside p ((j:R) - (n:R)) (r+1) at h
  unfold Outside at *
  grind

/-- A grid placement has a witness with a spare unit of scaled clearance.
The witness may be chosen after all n slots have been specified. -/
def GridGap {n : Nat} (u : Fin n → Vec3 R) (r : R) : Prop :=
  ∀ j : Fin n → Slot n, ∃ x : Vec3 R, InBall x ∧
    ∀ i, Outside ((n:R) * dot (u i) x) (slotValue (j i)) (r + 1)

/-- No translations cover the closed ball with common full width 2r/n.
The factor n appears on both sides of the offset, clearing the denominator. -/
def Misses {n : Nat} (u : Fin n → Vec3 R) (r : R) : Prop :=
  ∀ a : Fin n → R, ∃ x : Vec3 R, InBall x ∧
    ∀ i, Outside ((n:R) * dot (u i) x) ((n:R) * a i) r

/-- The reduction preserves the order of all three quantifiers. -/
theorem misses_of_grid {n : Nat} {u : Fin n → Vec3 R} {r : R}
    (hu : ∀ i, UnitVec (u i)) (h : GridGap u r) : Misses u r := by
  intro a
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice
    (fun i => choose_slot n ((n:R) * a i) r)
  obtain ⟨x,hx,hgap⟩ := h j
  refine ⟨x,hx,?_⟩
  intro i
  have nn : 0 ≤ (n:R) := OrderedRing.natCast_nonneg
  obtain ⟨hl,hr⟩ := dot_bounds (hu i) hx
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hl nn
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hr nn
  exact hj i _ (by grind) (by grind) (hgap i)

/-- The main target. Use floor(log₂ n) in place of a real logarithm.
The constant is a reciprocal integer. The common *full* width is
2 floor(log₂ n)/(K n), and K is independent of n. -/
def LogLowerBound (R : Type) [CommRing R] [LE R] [LT R] : Prop :=
  ∃ K N : Nat, 0 < K ∧ 0 < N ∧
    ∀ n : Nat, N ≤ n → ∃ u : Fin n → Vec3 R,
      (∀ i, UnitVec (u i)) ∧
      ∀ a : Fin n → R, ∃ x : Vec3 R, InBall x ∧
        ∀ i, Outside ((K:R) * ((n:R) * dot (u i) x))
          ((K:R) * ((n:R) * a i)) (n.log2 : R)

/-- It suffices to produce a grid gap at a scaled radius r with K r ≥ log₂ n.
Neither r nor the directions have to be the same at different n. -/
theorem lower_of_grid {K N : Nat} (hK : 0 < K) (hN : 0 < N)
    (build : ∀ n : Nat, N ≤ n → ∃ (u : Fin n → Vec3 R) (r : R),
      (∀ i, UnitVec (u i)) ∧ (n.log2:R) ≤ (K:R)*r ∧ GridGap u r) :
    LogLowerBound R := by
  refine ⟨K,N,hK,hN,?_⟩
  intro n hn
  obtain ⟨u,r,hu,hr,hg⟩ := build n hn
  refine ⟨u,hu,?_⟩
  intro a
  obtain ⟨x,hx,hout⟩ := misses_of_grid hu hg a
  refine ⟨x,hx,?_⟩
  intro i
  have hk : (0:R) < (K:R) := by
    simpa only [Semiring.natCast_zero] using
      OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 K hK
  rcases hout i with h|h
  · left
    have := OrderedRing.mul_lt_mul_of_pos_left h hk
    grind
  · right
    have := OrderedRing.mul_lt_mul_of_pos_left h hk
    grind

end Plank
