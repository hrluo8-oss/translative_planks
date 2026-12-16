module
public import Plank.Scales
public import Plank.Entropy

/-!
# Verification of the numerical inequalities

The dyadic base T leaves slack both for the cost of encoding a witness
and for the comparison error. All inequalities here hold for every s.
-/
@[expose] public section
namespace Plank.Scale
open Lean.Grind
set_option exponentiation.threshold 2048

private theorem powMul (x : Rat) (i j : Nat) : x^(i*j) = (x^i)^j := by
  induction j with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ j ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Rat.pow_succ]

private theorem powMono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (i : Nat) : x^i ≤ y^i := by
  induction i with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ i ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem divPos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

private theorem prob {j : Nat} (hj : 0 < j) :
    0 ≤ 1/(j:Rat) ∧ 1/(j:Rat) ≤ 1 := by
  have hp := Rat.natCast_pos.mpr hj
  refine ⟨Rat.le_of_lt (divPos (by grind) hp),Rat.le_of_mul_le_mul_right ?_ hp⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.one_mul]
  simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ j from hj)

private theorem even_J (s : Nat) : ∃ m, J s = 2*m := by
  have hk : 0 < k s := by unfold k; omega
  unfold J T
  rw [← Nat.pow_mul, show k s * 16 = (k s * 16 - 1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
  exact ⟨_,rfl⟩

/-- At most half a block of expected-deletion trials leaves a survival
probability of at least one half, by the elementary supporting line. -/
private theorem half {j m : Nat} (hj : 0 < j) (he : j = 2*m) :
    (1:Rat)/2 ≤ (1-1/(j:Rat))^m := by
  have hq : 0 ≤ 1-1/(j:Rat) := by have := (prob hj).2; grind
  have hscale : (j:Rat) = 2*(m:Rat) := by rw [he,Rat.natCast_mul,Rat.natCast_ofNat]
  have hdiv : (1:Rat)/(j:Rat)*j = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hj))
  have h := Baseline.tangent hq m 0
  rw [Rat.pow_zero, Rat.natCast_ofNat] at h
  have eq : 1/(j:Rat)*(2*(m:Rat)) = 1 := by rw [← hscale]; exact hdiv
  apply Rat.le_trans _ h
  clear h hq hscale hdiv
  grind

private theorem baseOne {j m l : Nat} (hj : 0 < j) (he : j = 2*m) (hl : 0 < l) :
    1/(2:Rat)^(4*l) < (1-1/(j:Rat))^(l*j) := by
  have hb := powMono (by grind) (half hj he) (2*l)
  rw [← powMul] at hb
  have he' : m*(2*l) = l*j := by rw [he]; ac_rfl
  rw [he'] at hb
  apply Std.lt_of_lt_of_le _ hb
  have htwo : (0:Rat) < 2 := by grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.pow_nonneg (n := 4*l) (Rat.le_of_lt htwo))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos htwo)),
      show 4*l=2*l+2*l by omega, Semiring.pow_add, ← Rat.mul_assoc, ← CommSemiring.mul_pow,
      show (1:Rat)/2*2=1 by grind, Semiring.one_pow, Rat.one_mul]
  have hnat := Nat.pow_lt_pow_right (a := 2) (m := 0) (n := 2*l) (by decide) (by omega)
  simpa only [Nat.pow_zero,Rat.natCast_pow,Rat.natCast_ofNat] using
    Rat.natCast_lt_natCast.mpr hnat

theorem base (s : Nat) {size : Nat} (hs : 0 < size) :
    (params s size).gap < (size:Rat)*(1-(params s size).β)^(params s size).L := by
  obtain ⟨m,he⟩ := even_J s
  have h := baseOne (l := 1024*(s+2)) (J_pos s) he (by omega)
  have h' := Rat.mul_lt_mul_of_pos_left h (Rat.natCast_pos.mpr hs)
  dsimp only [params,T,k]
  rw [Rat.natCast_pow,Rat.natCast_ofNat,show 4096*(s+2) = 4*(1024*(s+2)) by omega]
  rw [Rat.div_def]
  rw [Rat.div_def (1:Rat) ((2:Rat)^(4*(1024*(s+2)))), Rat.one_mul] at h'
  exact h'

private theorem half_power (s : Nat) :
    (1/2:Rat)^(params s 0).k * (T s:Rat)^3 = 1 := by
  dsimp only [params,T]
  rw [Rat.natCast_pow, Rat.natCast_ofNat, ← powMul, Nat.mul_comm 3 (k s),
      ← CommSemiring.mul_pow, show (1:Rat)/2*2 = 1 by grind, Semiring.one_pow]

private theorem factor (s : Nat) :
    (2:Rat)^(28*((params s 0).k)) = (T s:Rat)^84 := by
  dsimp only [params,T]
  rw [Rat.natCast_pow, Rat.natCast_ofNat, ← powMul,
      show 28*(3*k s) = k s * 84 by omega]

private theorem scaled_margin {x y : Rat} (hx : 0 < x) (hy : 0 < y)
    (hx6 : 6 ≤ x) (z : Rat) (hz : z * x^3 = 1) :
    x^84 * (y/x^600 + y/x^600) + z * (y/x^511) ≤ y/(2*x^513) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (show (0:Rat)<2 by grind)
    (Rat.pow_pos (n := 516) hx))
  have h1 : x^84 * (y/x^600 + y/x^600) * (2*x^516) = 4*y := by
    rw [show y/x^600 + y/x^600 = 2 * (y/x^600) by grind]
    calc
      _ = (2*2)*((y/x^600)*(x^84*x^516)) := by grind
      _ = _ := by
        rw [← Semiring.pow_add, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hx))]
        grind
  have h2 : z * (y/x^511) * (2*x^516) = (2*y)*x^2 := by
    rw [show x^516 = x^511*x^3*x^2 by
      rw [← Semiring.pow_add, ← Semiring.pow_add]]
    calc
      _ = 2 * ((z*x^3)*((y/x^511)*x^511))*x^2 := by grind
      _ = _ := by
        rw [hz,Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hx))]
  have h3 : y/(2*x^513) * (2*x^516) = y*x^3 := by
    rw [show x^516 = x^513*x^3 by rw [← Semiring.pow_add],
      ← Rat.mul_assoc 2, ← Rat.mul_assoc, Rat.div_mul_cancel
        (Rat.ne_of_gt (Rat.mul_pos (by grind) (Rat.pow_pos hx)))]
  rw [Rat.add_mul, h1,h2,h3]
  have h4 := Rat.mul_le_mul_of_nonneg_right hx6 (Rat.pow_nonneg (n:=2) (Rat.le_of_lt hx))
  have h5 := powMono (show (0:Rat) ≤ 1 by grind) (show (1:Rat) ≤ x by grind) 2
  have h6 : 4+2*x^2 ≤ x^3 := by grind
  have := Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt hy)
  grind

private theorem remnant {x y : Rat} (hx : 0 < x) :
    (y/x - x^512 * (y/(2*x^513))) * (2*x) = y := by
  have h1 : y/x * (2*x) = 2*y := by
    rw [show y/x*(2*x) = 2*(y/x*x) by grind,Rat.div_mul_cancel (Rat.ne_of_gt hx)]
  have h2 : x^512 * (y/(2*x^513)) * (2*x) = y := by
    rw [show x^512 * (y/(2*x^513)) * (2*x) = y/(2*x^513)*(2*(x^512*x)) by grind,
      ← Rat.pow_succ, Rat.div_mul_cancel (Rat.ne_of_gt
        (Rat.mul_pos (by grind) (Rat.pow_pos hx)))]
  grind

private theorem scaled_many {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hx6 : 6 ≤ x) :
    11 * (y/x^511) * x^508 ≤ 10 * (y/x - x^512 * (y/(2*x^513))) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (show (0:Rat)<2 by grind)
    (Rat.pow_pos (n := 3) hx))
  have eq1 : 11 * (y/x^511) * x^508 * (2*x^3) = 22*y := by
    calc
      _ = 22*((y/x^511)*(x^508*x^3)) := by grind
      _ = _ := by rw [← Semiring.pow_add,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hx))]
  have eq2 (u : Rat) : 10*u*(2*x^3) = 10*(u*(2*x))*x^2 := by grind
  rw [eq1,eq2,remnant hx]
  have h6 := powMono (by grind) hx6 2
  have := Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt hy)
  grind

theorem valid (s : Nat) {size : Nat} (hs : 0 < size) :
    (params s size).ValidAt (n s) size := by
  have hx := Rat.natCast_pos.mpr (T_pos s)
  have hlarge : 6 ≤ (T s:Rat) := by
    have h6 : 6 ≤ T s := Nat.le_trans (by decide) (T_large s)
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h6
  have hy := Rat.natCast_pos.mpr hs
  refine ⟨prob (J_pos s),Rat.le_of_lt (divPos hy (Rat.pow_pos hx)),
    Rat.le_of_lt (divPos hy (Rat.mul_pos (by grind) (Rat.pow_pos hx))),
    divPos hy (Rat.pow_pos hx), base s hs,?_,?_⟩
  · dsimp only [params]
    rw [show (2:Rat)^(28*(3*k s)) = (T s:Rat)^84 from factor s]
    exact scaled_margin hx hy hlarge _ (half_power s)
  · dsimp only [params,n]
    rw [Rat.natCast_pow,Rat.natCast_pow]
    exact scaled_many hx hy hlarge

private theorem scaled_budget {x y m : Rat} (hx : 0 < x) (hy : 0 < y)
    (h120 : 120 ≤ x^14) (hsmall : x^300 ≤ x^496)
    (h : y/x - x^512 * (y/(2*x^513)) < y/x^511 * m) :
    (1/20:Rat)*m + x^512*(1/(x^16)) + x^300 ≤ m/11 := by
  have hsize : x^510 < 2*m := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hy)
    have h' := Rat.mul_lt_mul_of_pos_right h (Rat.mul_pos (show (0:Rat)<2 by grind)
      (Rat.pow_pos (n:=511) hx))
    have eq1 (z : Rat) : z*(2*x^511) = z*(2*x)*x^510 := by grind
    have eq2 (z : Rat) : z*m*(2*x^511) = z*x^511*(2*m) := by grind
    rwa [eq1,remnant hx,eq2,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hx))] at h'
  have hterm : x^512*(1/x^16) = x^496 := by
    rw [Rat.mul_comm, show x^512=x^16*x^496 by rw [← Semiring.pow_add],
      ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hx)), Rat.one_mul]
  have hbound := Rat.mul_le_mul_of_nonneg_right h120
    (Rat.pow_nonneg (n:=496) (Rat.le_of_lt hx))
  rw [← Semiring.pow_add] at hbound
  rw [hterm]
  have hpos := Rat.pow_pos (n:=496) hx
  grind

theorem budget (s : Nat) {size : Nat} (hs : 0 < size) :
    ∀ m : Nat, (params s size).gap - (n s:Rat)*(params s size).τ < (params s size).K*(m:Rat) →
      Sampling.p*(m:Rat) + (n s:Rat)*(params s size).β + (T s:Rat)^300 ≤ (m:Rat)/11 := by
  have h120 : 120 ≤ T s ^ 14 :=
    Nat.le_trans (by decide) (Nat.le_trans (T_large s) (Nat.le_self_pow (by decide) _))
  have hsmall : T s ^ 300 ≤ T s ^ 496 := Nat.pow_le_pow_right (T_pos s) (by decide)
  have h1 := Rat.natCast_le_natCast.mpr h120
  have h2 := Rat.natCast_le_natCast.mpr hsmall
  simp only [Rat.natCast_pow,Rat.natCast_ofNat] at h1 h2
  intro m hm
  dsimp only [params,n,J] at hm ⊢
  simp only [Rat.natCast_pow] at hm ⊢
  exact scaled_budget (Rat.natCast_pos.mpr (T_pos s)) (Rat.natCast_pos.mpr hs) h1 h2 hm

theorem wide_limit (s size : Nat) :
    (n s:Rat)*500*((s:Rat)+2)*(J s:Rat)/(n s:Rat) ≤ ((params s size).L:Rat) := by
  have hn := Rat.natCast_pos.mpr (n_pos s)
  have eq (x y z : Rat) : x*500*y*z = 500*(y*z)*x := by grind
  rw [eq, Rat.mul_div_cancel (Rat.ne_of_gt hn)]
  dsimp only [params]
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  have hmul := Rat.mul_nonneg (show (0:Rat) ≤ s + 2 by grind)
    (show (0:Rat) ≤ J s from Rat.natCast_nonneg)
  grind

theorem alpha_bound (s : Nat) : 1 + 2*n s*(n s + n s + 1) ≤ (T s ^ 104)^10 := by
  have hn := n_pos s
  have h1 : 1 + 2*n s*(n s+n s+1) ≤ 7*(n s*n s) := by
    have hsq := Nat.mul_le_mul_left (n s) hn
    rw [Nat.mul_one] at hsq
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  have h7 : 7 ≤ T s ^ 16 :=
    Nat.le_trans (by decide) (Nat.le_trans (T_large s) (Nat.le_self_pow (by decide) _))
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right _ h7)
  unfold n at h2
  rw [← Nat.pow_mul]
  rw [← Nat.pow_add, ← Nat.pow_add] at h2
  exact h2

theorem single_bound (s : Nat) : 8*(T s)^4*(T s)^104*1 ≤ B s := by
  have h8 : 8 ≤ T s ^ 12 :=
    Nat.le_trans (by decide) (Nat.le_trans (T_large s) (Nat.le_self_pow (by decide) _))
  rw [Nat.mul_one,Nat.mul_assoc,← Nat.pow_add]
  have h := Nat.mul_le_mul_right (T s^(4+104)) h8
  rw [← Nat.pow_add] at h
  exact h

theorem counting (s size : Nat) :
    2 * witnessCost (n s) (n s + n s + 1) (params s size).minTests 1 (B s) < B s ^ n s := by
  have ht := T_pos s
  apply witnessCost_small _ _ _ _ _ ((T s)^4) ((T s)^104) (Nat.pow_pos ht)
    _ _ (alpha_bound s) (single_bound s) (Nat.pow_pos ht)
  · exact Nat.le_trans (by decide) (Nat.le_trans (T_large s) (Nat.le_self_pow (by decide) _))
  · dsimp only [params,n]
    rw [← Nat.pow_add]
    exact Nat.le_refl _

end Plank.Scale
