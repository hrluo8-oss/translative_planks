module
public import Plank.Mesh
public import Plank.Scales

/-!
# Scalar estimates for the chosen mesh

The weighted box has total mass Q^6. A single narrow slab has mass
at most 125 Q^5 r. The spare factor in the exponent of T pays for
both the narrow and the widened plank.
-/
@[expose] public section
namespace Plank.Mesh
open Scale Shells
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

private theorem single_scalar {t D Q r : Rat} (ht : 1 ≤ t)
    (hQ : Q = D * t^512) (hr : 500*r ≤ D*t)
    (hp : 0 ≤ Q) :
    500*Q^5*r ≤ Q^6/t^511 ∧ 500*Q^5*r ≤ Q^6/t^488 := by
  have hpos : 0 < t := by grind
  have h1 : 500*Q^5*r*t^511 ≤ Q^6 := by
    have h := Rat.mul_le_mul_of_nonneg_left hr
      (Rat.mul_nonneg (Rat.pow_nonneg (n:=5) hp)
        (Rat.pow_nonneg (n:=511) (Rat.le_of_lt hpos)))
    calc
      _ = Q^5*t^511*(500*r) := by grind
      _ ≤ Q^5*t^511*(D*t) := h
      _ = Q^5*(D*t^512) := by
        rw [show t^512 = t^511*t from Lean.Grind.Semiring.pow_succ _ _]
        grind
      _ = Q^6 := by rw [← hQ]; grind
  have h2 : 500*Q^5*r*t^488 ≤ Q^6 := by
    have hlo : 1 ≤ t^23 := by
      have hpow (k : Nat) : 1 ≤ t^k := by
        induction k with
        | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Rat.le_refl
        | succ k ih =>
          rw [Lean.Grind.Semiring.pow_succ]
          have := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt hpos)
          grind
      exact hpow _
    by_cases hb : 0 ≤ 500*Q^5*r*t^488
    · have hx := Rat.mul_le_mul_of_nonneg_left hlo hb
      rw [Rat.mul_one,Rat.mul_assoc _ (t^488) (t^23),← Lean.Grind.Semiring.pow_add] at hx
      exact Rat.le_trans hx h1
    · exact Rat.le_trans (Rat.le_of_lt (Std.not_le.mp hb)) (Rat.pow_nonneg hp)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=511) hpos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hpos))]
    exact h1
  · apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=488) hpos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hpos))]
    exact h2

private theorem wide_scalar {q d x n j : Rat} (hx : 0 ≤ x) (hj : 0 ≤ j)
    (hq : q = d*n) :
    n * (125*q^5 * (j*(4*d*x))) ≤ q^6 * (1024*x*j) := by
  have hp : 0 ≤ q^6 := by
    have := Lean.Grind.OrderedRing.sq_nonneg (a:=q^3)
    grind
  have := Rat.mul_nonneg hp (Rat.mul_nonneg hx hj)
  calc
    _ = 500 * (q^5 * (d*n)) * (x*j) := by grind
    _ ≤ _ := by rw [← hq]; grind

variable {s : Nat} (m : Mesh (n s) s (J s))

theorem Q_pos : 0 < m.Q := Nat.mul_pos m.pos (n_pos s)

theorem Q_eq : (m.Q:Rat) = (m.D:Rat)*(T s:Rat)^512 := by
  have h (d t : Nat) : ((d * t^512 : Nat):Rat) = (d:Rat) * (t:Rat)^512 := by
    rw [Rat.natCast_mul,Rat.natCast_pow]
  exact h m.D (T s)

theorem big (s : Nat) : (48000:Rat) ≤ (T s:Rat) := by
  have h : 48000 ≤ T s := Nat.le_trans (by decide) (T_large s)
  simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h

theorem radius_bound : 500*m.r ≤ (m.D:Rat)*(T s:Rat) := by
  have h : 2000*(s+2) ≤ T s := Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (T_ge s)
  have hh := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hh
  have := Rat.mul_le_mul_of_nonneg_left hh (Rat.natCast_nonneg (a:=m.D))
  unfold r latticeRadius
  grind

theorem single_bound :
    500*(m.Q:Rat)^5*m.r ≤ (m.Q:Rat)^6/(T s:Rat)^511 ∧
    500*(m.Q:Rat)^5*m.r ≤ (m.Q:Rat)^6/(T s:Rat)^488 :=
  single_scalar (Rat.le_trans (by grind) (big s)) m.Q_eq m.radius_bound Rat.natCast_nonneg

theorem wide_bound (size : Nat) : (n s:Rat) * (125*(m.Q:Rat)^5*((J s:Rat)*m.r)) ≤
    (m.Q:Rat)^6 * ((params s size).L:Rat) := by
  simp only [params,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add]
  have hs : (0:Rat) ≤ (s:Rat)+2 := by
    have : (0:Rat) ≤ (s:Rat) := Rat.natCast_nonneg
    grind
  exact wide_scalar hs Rat.natCast_nonneg rfl

end Plank.Mesh
