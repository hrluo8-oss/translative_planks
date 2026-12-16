module
public import Plank.Scales
public import Plank.Angles
public import Plank.Annulus
import all Plank.Subsequence
import all Plank.Angles

/-!
# Changing the number of directions and normalizing the lattice shell

Take the next available size on our geometric sequence. By choosing the
initial cutoff large enough we can also require an arbitrary lower bound
on the scale index. Normalizing an integer vector from the shell then
costs at most a factor of 2d compared with the outer radius.
-/

@[expose] public section
namespace Plank.Atlas

private theorem large_sizes (b L : Nat) (hb : 0 < b) :
    ∃ K n₀ : Nat, 0 < K ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ s : Nat,
      L ≤ s ∧ n ≤ 2^(b*(s+2)) ∧ n.log2 * 2^(b*(s+2)) ≤ s*(K*n) := by
  let K := 3*b * 2^b
  have ha : 0 < 3*b := Nat.mul_pos (by decide) hb
  have hcut : 2^(3*b) ≤ 2^(3*b*(L+1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have htwo : 2 ≤ 2^(3*b) := Nat.le_self_pow (Nat.ne_of_gt ha) 2
  refine ⟨K,2^(3*b*(L+1)),Nat.mul_pos ha (Nat.pow_pos (by decide)),Nat.le_trans htwo hcut,?_⟩
  intro n hn
  obtain ⟨s,hlo,hhi,hlog⟩ := Plank.bracket b hb (Nat.le_trans hcut hn)
  have hn' := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have hs := Nat.le_of_mul_le_mul_left
    (Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt hn')).mpr hn) hlog) ha
  refine ⟨s,Nat.le_trans (Nat.le_succ L) hs,hlo,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul hlog hhi)
  rw [Nat.mul_comm (3*b) s]
  simp only [K,Nat.mul_assoc,Nat.le_refl]

set_option exponentiation.threshold 1024 in
theorem sizes (L : Nat) :
    ∃ K n₀ : Nat, 0 < K ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ s : Nat,
      L ≤ s ∧ n ≤ Scale.n s ∧ n.log2 * Scale.n s ≤ s*(K*n) := by
  have he (s : Nat) : Scale.n s = 2^((4096*512)*(s+2)) := by
    unfold Scale.n Scale.T Scale.k
    rw [← Nat.pow_mul,Nat.mul_assoc,Nat.mul_comm (s+2) 512,← Nat.mul_assoc]
  simp only [he]
  exact large_sizes (4096*512) L (by decide)

private theorem square_bound {x y : Rat} (h : x.abs ≤ y) : x*x ≤ y*y := by
  have hy := Rat.le_trans Rat.abs_nonneg h
  have he : x*x = x.abs*x.abs := by
    rcases Rat.le_total (a:=0) (b:=x) with hp | hp
    · rw [Rat.abs_of_nonneg hp]
    · rw [Rat.abs_of_nonpos hp]; grind
  rw [he]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left h hy)

private theorem sum_bound {d : Nat} {z : Fin d → Int} {a : Rat}
    (h : ∀ i, (z i:Rat).abs ≤ a) (is : List (Fin d)) :
    (((is.map fun i => z i * z i).sum : Int) : Rat) ≤ (is.length:Rat)*(a*a) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Rat.intCast_add,Rat.intCast_mul,
      Rat.natCast_add,Rat.natCast_ofNat]
    have hi := square_bound (h i)
    grind

private theorem unsquare {M a d : Rat} (hd : 1 ≤ d) (ha : 0 ≤ a)
    (h : M^2 ≤ 4*(d*(a*a))) : M ≤ 2*d*a := by
  have hd' : 0 ≤ d := by grind
  have hd2 := Rat.mul_le_mul_of_nonneg_left hd hd'
  have hs := Rat.mul_le_mul_of_nonneg_right hd2 (Rat.mul_nonneg ha ha)
  have hp : 0 ≤ 2*d*a := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hd') ha
  apply Std.not_lt.mp
  intro hlt
  have h1 : 0 < M - 2*d*a := by grind
  have h2 : 0 < M + 2*d*a := by grind
  have := Rat.mul_pos h1 h2
  grind

theorem den_bound {d M : Nat} {z : Fin d → Int} (h : z ∈ Annulus.shell d M)
    {den : Int} {u : Fin d → Rat} (hu : Good u)
    (hz : ∀ i, (z i:Rat) = (den:Rat)*u i) :
    (M:Rat) ≤ 2*(d:Rat)*(den:Rat).abs := by
  obtain ⟨p,_⟩ := hu.2
  have hd : (1:Rat) ≤ (d:Rat) :=
    Rat.natCast_le_natCast.mpr (show 1 ≤ d from Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)
  have hb (i : Fin d) : (z i:Rat).abs ≤ (den:Rat).abs := by
    rw [hz, Rat.mul_comm]
    exact mult_le (hu.1 i)
  have hs := sum_bound hb (List.finRange d)
  rw [List.length_finRange] at hs
  have hm := Rat.intCast_le_intCast.mpr (Annulus.mem_shell.mp h).2.1
  rw [Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_ofNat] at hm
  exact unsquare hd Rat.abs_nonneg
    (Rat.le_trans hm (Rat.mul_le_mul_of_nonneg_left hs (by decide)))

end Plank.Atlas
