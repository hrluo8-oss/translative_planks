module
public import Plank.Offset

/-!
# Integer certificates for a gap in the covering

All coordinates in a certificate have one common positive denominator D.
Clearing D² from each dot product leaves only integer comparisons. Directions
are fixed before the grid assignment, but a witness point may depend on it.
A certificate at radius s uses a spare unit of clearance for rounding offsets.
-/

@[expose] public section
namespace Plank

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- An integer test at a single size. Dividing the directions and the witness
by D gives unit normals and a point in the closed unit ball. The extra unit
in s + 1 is exactly the allowance in GridGap. -/
structure GridCertificate (n s D : Nat) (u : Fin n → Vec3 Int) : Prop where
  positive : 0 < D
  norm : ∀ i, dot (u i) (u i) = (D : Int) ^ 2
  gap : ∀ j : Fin n → Slot n, ∃ w : Vec3 Int, dot w w ≤ (D : Int) ^ 2 ∧
    ∀ i, Outside ((n : Int) * dot (u i) w)
      ((((j i).val : Int) - (n : Int)) * (D : Int) ^ 2)
      (((s : Int) + 1) * (D : Int) ^ 2)

/-- An all-sizes certificate criterion. There is no prescribed growth
rate for the common denominator. -/
def IntegerLogGaps : Prop :=
  ∃ K N : Nat, 0 < K ∧ 0 < N ∧
    ∀ n : Nat, N ≤ n → ∃ (s D : Nat) (u : Fin n → Vec3 Int),
      n.log2 ≤ K * s ∧ GridCertificate n s D u

section Transfer

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Recover coordinates using q, the reciprocal of D. -/
def scaledVec (q : R) (v : Vec3 Int) : Vec3 R :=
  ⟨(v.x : R) * q, (v.y : R) * q, (v.z : R) * q⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_scaledVec (q : R) (v w : Vec3 Int) :
    dot (scaledVec q v) (scaledVec q w) = ((dot v w : Int) : R) * q ^ 2 := by
  simp only [scaledVec, dot, Ring.intCast_add, Ring.intCast_mul]
  grind

private theorem cast_lt {a b : Int} (h : a < b) : (a : R) < (b : R) := by
  have hp := OrderedRing.pos_intCast_of_pos (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at hp
  exact OrderedAdd.sub_pos_iff.mp hp

private theorem cast_le {a b : Int} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have hp := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at hp
  exact OrderedAdd.sub_nonneg_iff.mp hp

private theorem scale_outside {D : Nat} {q : R} {p a r : Int}
    (hscale : (D : R) ^ 2 * q ^ 2 = 1) (hpos : 0 < q ^ 2)
    (h : Outside p (a * (D : Int) ^ 2) (r * (D : Int) ^ 2)) :
    Outside ((p : R) * q ^ 2) (a : R) (r : R) := by
  rcases h with h | h
  · left
    have hm := OrderedRing.mul_lt_mul_of_pos_right (cast_lt h) hpos
    simpa only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_pow,
      Ring.intCast_natCast, Semiring.right_distrib, Semiring.mul_assoc,
      hscale, Semiring.mul_one] using hm
  · right
    have hm := OrderedRing.mul_lt_mul_of_pos_right (cast_lt h) hpos
    simpa only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_pow,
      Ring.intCast_natCast, Semiring.right_distrib, Semiring.mul_assoc,
      hscale, Semiring.mul_one] using hm

variable {n s D : Nat} {u : Fin n → Vec3 Int}

/-- The fixed-size transfer needs only a reciprocal of this denominator. -/
theorem GridCertificate.transfer (c : GridCertificate n s D u)
    {q : R} (hq : (D : R) * q = 1) :
    (∀ i, UnitVec (scaledVec q (u i))) ∧
      GridGap (fun i => scaledVec q (u i)) (s : R) := by
  have hscale : (D : R) ^ 2 * q ^ 2 = 1 := by
    calc
      _ = ((D : R) * q) ^ 2 := by grind
      _ = 1 := by rw [hq]; grind
  have hpos : 0 < q ^ 2 := by
    apply Std.not_le.mp
    intro h
    have hn := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (OrderedRing.sq_nonneg (a := (D : R))) h
    rw [hscale] at hn
    exact Std.not_le.mpr OrderedRing.zero_lt_one hn
  constructor
  · intro i
    unfold UnitVec
    rw [dot_scaledVec, c.norm i, Ring.intCast_pow, Ring.intCast_natCast, hscale]
  · intro j
    obtain ⟨w, hw, hgap⟩ := c.gap j
    refine ⟨scaledVec q w, ?_, ?_⟩
    · have hb := OrderedRing.mul_le_mul_of_nonneg_right (cast_le hw) (Std.le_of_lt hpos)
      rw [Ring.intCast_pow, Ring.intCast_natCast, hscale] at hb
      unfold InBall
      rw [dot_scaledVec]
      exact hb
    · intro i
      have hout := scale_outside hscale hpos (hgap i)
      unfold slotValue
      rw [dot_scaledVec]
      simpa only [Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_natCast,
        Ring.intCast_add, Ring.intCast_one, Semiring.mul_assoc] using hout

/-- In particular, the certificate rules out arbitrary translations at the
original scaled half-width s. -/
theorem GridCertificate.misses (c : GridCertificate n s D u)
    {q : R} (hq : (D : R) * q = 1) :
    Misses (fun i => scaledVec q (u i)) (s : R) := by
  obtain ⟨hu, hg⟩ := c.transfer hq
  exact misses_of_grid hu hg

/-- A family of integer certificates suffices over any ordered commutative
ring in which positive integers have reciprocals. -/
theorem lower_of_certificates (h : IntegerLogGaps)
    (inv : ∀ d : Nat, 0 < d → ∃ q : R, (d : R) * q = 1) : LogLowerBound R := by
  obtain ⟨K, N, hK, hN, build⟩ := h
  apply lower_of_grid hK hN
  intro n hn
  obtain ⟨s, D, u, hs, c⟩ := build n hn
  obtain ⟨q, hq⟩ := inv D c.positive
  obtain ⟨hu, hg⟩ := c.transfer hq
  refine ⟨fun i => scaledVec q (u i), (s : R), hu, ?_, hg⟩
  simpa only [Semiring.natCast_mul] using
    OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hs

end Transfer

/-- The field version has the integer existence problem as its only hypothesis. -/
theorem lower_of_integer_gaps (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (h : IntegerLogGaps) : LogLowerBound R := by
  apply lower_of_certificates h
  intro d hd
  have hp := OrderedRing.pos_natCast_of_pos (R := R) d hd
  exact ⟨(d : R)⁻¹, Field.mul_inv_cancel (Preorder.ne_of_gt hp)⟩

end Plank
