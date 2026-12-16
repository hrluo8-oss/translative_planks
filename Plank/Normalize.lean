module

public import Plank.Embed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Transferring a missed slot to the original plank

Rounding a multiple of a normal changes its projection by at most one on
the unit ball of the ℓ¹ norm. Rounding an offset costs one further unit
in the scale of the slot grid. We choose the slot before the test point.
-/

public section
noncomputable section
namespace Plank.Atlas

private theorem dot_le_one {d : ℕ} {f x : Fin d → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hx : (∑ i, |x i|) ≤ 1) :
    |∑ i, f i * x i| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hx)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf i)

private theorem scale_error {d N M s D t g : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hNM : N ≤ M) (hs : 8*d^4 ≤ s) (hD : M ≤ 2*d*D)
    (ht : |t| ≤ M) (hg : 0 ≤ g) (hw : 8*d^4*(N*g) ≤ s) :
    2*d^3*(N * (1 + |t| * g)) ≤ D*s := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hM : 0 < M := hN.trans_le hNM
  have hb := mul_le_mul_of_nonneg_left hs hN.le
  have hc := mul_le_mul_of_nonneg_right hNM hs0
  have he := mul_le_mul_of_nonneg_left hw hM.le
  have hf := mul_le_mul_of_nonneg_right ht (show 0 ≤ 8*d^4*N*g by positivity)
  have hi := mul_le_mul_of_nonneg_right hD hs0
  apply le_of_mul_le_mul_left _ (show 0 < 4*d by positivity)
  linarith only [hb,hc,he,hf,hi]

private theorem near_slot {d N M s D t U V a : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hNM : N ≤ M) (hs : 8*d^4 ≤ s) (hD : M ≤ 2*d*|D|) (ht : |t| ≤ M)
    (he : |D*U - t*V| ≤ 1) (hw : 8*d^4*(N*|V-a|) ≤ s) :
    |N * U - N*t*a/D| ≤ s/(2*d^3) := by
  have hDpos : 0 < |D| := by
    have h : 0 < 2*d*|D| := hN.trans_le (hNM.trans hD)
    exact pos_of_mul_pos_right h (by positivity)
  have hDne := abs_pos.mp hDpos
  have hcore : |D| * |N * U - N*t*a/D| ≤ N * (1 + |t| * |V-a|) := by
    rw [← abs_mul, show D * (N * U - N*t*a/D) = N * ((D*U - t*V) + t*(V-a)) by
      field_simp
      ring, abs_mul, abs_of_pos hN]
    apply mul_le_mul_of_nonneg_left _ hN.le
    exact (abs_add_le _ _).trans (add_le_add he (le_of_eq (abs_mul _ _)))
  have h₁ := scale_error hd hN hNM hs hD ht (abs_nonneg _) hw
  have h₂ := mul_le_mul_of_nonneg_left hcore (show 0 ≤ 2*d^3 by positivity)
  apply (le_div_iff₀ (show 0 < 2*d^3 by positivity)).mpr
  apply le_of_mul_le_mul_left _ hDpos
  linarith only [h₁,h₂]

private theorem outside_iff (p q r : ℝ) : Outside p q r ↔ r < |p-q| := by
  unfold Outside
  rw [lt_abs]
  constructor
  · rintro (h|h)
    · right; linarith
    · left; linarith
  · rintro (h|h)
    · right; linarith
    · left; linarith

/-- A single grid slot certifies separation from the plank of offset a
for every possible point returned by the lattice argument. -/
theorem normalize_slot {d n N M s K : ℕ}
    (hd : 3 ≤ d) (hn : 0 < n) (hnN : n ≤ N) (hNM : N ≤ M) (hK : 0 < K)
    (hnum : n.log2 * N ≤ s * (K * n)) (hs : 8*d*d*d*d ≤ s)
    {u : Fin d → ℚ} {v : Fin d → ℝ} (a : ℝ) {t : ℝ} {z : Fin d → ℤ} {den : ℤ}
    (hden : (M:ℝ) ≤ 2*d*|(den:ℝ)|)
    (hz : ∀ i, (z i:ℚ) = (den:ℚ)*u i)
    (hw : ∀ i, |(z i:ℝ) - t*v i| ≤ 1)
    (ht : |t| ≤ (M:ℝ)) (hu : Good u) :
    ∃ j : Slot N, ∀ x : Fin d → ℝ, (∑ i, |x i|) ≤ 1 →
      (s:ℝ) ≤ (d:ℝ)^3 * |(N:ℝ)*(∑ i,(u i:ℝ)*x i) - slotValue j| →
      (n.log2:ℝ) / (((8*d*d*d*d*K:ℕ):ℝ)*n) < |(∑ i,v i*x i) - a| := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (hn.trans_le hnN)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hs' : 8*(d:ℝ)^4 ≤ s := by
    have h : 8*(d:ℝ)*d*d*d ≤ s := by exact_mod_cast hs
    linarith only [h]
  have hr : (s:ℝ)/(2*(d:ℝ)^3) + 1 < (s:ℝ)/(d:ℝ)^3 := by
    have h := mul_le_mul_of_nonneg_right hd3 (show 0 ≤ 8*(d:ℝ)^3 by positivity)
    field_simp
    linarith only [h, hs', show 0 < (d:ℝ)^3 by positivity]
  obtain ⟨j,hj⟩ := choose_slot N ((N:ℝ)*t*a/den) ((s:ℝ)/(2*(d:ℝ)^3))
  refine ⟨j, ?_⟩
  intro x hx hgap
  let U := ∑ i, (u i:ℝ)*x i
  let V := ∑ i, v i*x i
  have hU : |U| ≤ 1 := by
    apply dot_le_one _ hx
    intro i
    apply abs_le.mpr
    obtain ⟨lo,hi⟩ := hu.1 i
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  have hNU : |(N:ℝ)*U| ≤ N := by
    rw [abs_mul, abs_of_pos hN]
    exact mul_le_of_le_one_right hN.le hU
  have hfar : (s:ℝ)/(2*(d:ℝ)^3) < |(N:ℝ) * U - (N:ℝ)*t*a/den| := by
    apply (outside_iff _ _ _).mp
    apply hj _ (abs_le.mp hNU).1 (abs_le.mp hNU).2
    apply (outside_iff _ _ _).mpr
    apply hr.trans_le
    exact (div_le_iff₀' (by positivity)).mpr hgap
  have he : |(den:ℝ)*U - t*V| ≤ 1 := by
    let f (i : Fin d) := (den:ℝ) * (u i:ℝ) - t*v i
    have hf (i : Fin d) : |f i| ≤ 1 := by
      have eq : (z i:ℝ) = (den:ℝ) * (u i:ℝ) := by exact_mod_cast hz i
      unfold f
      rw [← eq]
      exact hw i
    have hdot := dot_le_one hf hx
    unfold U V
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simpa only [f, sub_mul, mul_assoc] using hdot
  by_contra! hle
  have hW : 8*(d:ℝ)^4*((N:ℝ)*|V-a|) ≤ s := by
    have hnum' : (n.log2:ℝ) * N ≤ (s:ℝ) * (K * (n:ℝ)) := by exact_mod_cast hnum
    have hle' : |V-a| ≤ (n.log2:ℝ) / (((8*d*d*d*d*K:ℕ):ℝ)*n) := hle
    push_cast at hle'
    have h₁ := (le_div_iff₀ (by positivity)).mp hle'
    have h₂ := mul_le_mul_of_nonneg_right h₁ hN.le
    apply le_of_mul_le_mul_right _ (mul_pos hK0 hn0)
    linarith only [hnum', h₂]
  exact hfar.not_ge (near_slot hd0 hN (by exact_mod_cast hNM) hs' hden ht he hW)

end Plank.Atlas
