module
public import Plank.Refine
public import Plank.VolumeBounds
import Mathlib.Tactic.Linarith

/-!
# Volume from counts on fine grids

Any finite family of cubes in the domain can be subdivided to reach a
mesh where the counting estimate applies. At that mesh all the good
cubes lie in S. Taking the supremum over the original families gives
the same proportion for inner volume.
-/
public section
namespace Plank.Annulus
open Plank.Product

private theorem good_count {A : Type} (xs : List A) (bad : A → Bool) {n : ℕ}
    (hn : 0 < n) (hc : n^2 * xs.countP bad ≤ xs.length) :
    (1 - 1 / (n:ℝ)^2) * (xs.length:ℝ) ≤
      ((xs.filter (fun z => ¬bad z)).length : ℝ) := by
  have ht := List.length_eq_countP_add_countP bad (l := xs)
  rw [List.countP_eq_length_filter (p := fun z => ¬bad z)] at ht
  have ht' : (xs.length : ℝ) = (xs.countP bad : ℝ) +
      ((xs.filter (fun z => ¬bad z)).length : ℝ) := by exact_mod_cast ht
  have hc' : (n:ℝ)^2 * (xs.countP bad : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hc
  have hbad : (xs.countP bad : ℝ) ≤ (xs.length:ℝ) / (n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2)).mpr
    rw [mul_comm]
    exact hc'
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith only [ht', hbad]

theorem volume_ratio {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n)
    (S : Set (Fin n → Fin d → ℝ)) (hsub : S ⊆ domain d n)
    (M₀ : ℕ)
    (h : ∀ M ≥ M₀, ∃ bad : (Fin n → Fin d → ℤ) → Bool,
      n^2 * (draws (full d M) n).countP bad ≤ (draws (full d M) n).length ∧
      ∀ z ∈ draws (full d M) n, bad z = false → ∀ y, cube M z y → y ∈ S) :
    0 < vol (domain d n) ∧ 1 - 1 / (n:ℝ)^2 ≤ vol S / vol (domain d n) := by
  have hpos := domain_pos (n := n) hd
  have hbdd := contents_bdd hsub
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 1 < (n:ℝ)^2 := by nlinarith only [hn']
  have hr : 0 < 1 - 1 / (n:ℝ)^2 :=
    sub_pos.mpr ((div_lt_one (by linarith only [hn2])).mpr hn2)
  refine ⟨hpos, (le_div_iff₀ hpos).mpr ?_⟩
  rw [mul_comm]
  apply (le_div_iff₀ hr).mp
  have hne : (contents (domain d n)).Nonempty :=
    ⟨0, 1, [], Nat.zero_lt_one, List.nodup_nil, by simp, by simp⟩
  apply csSup_le hne
  intro b hb
  obtain ⟨M, L, hM₀, hM, hL, hin, rfl⟩ := refine_content hb M₀
  obtain ⟨bad, hc, hg⟩ := h M hM₀
  let xs := draws (full d M) n
  let good := xs.filter (fun z => ¬bad z)
  have hx : xs.Nodup := draws_nodup (full_nodup d M) n
  have hlen : (L.length : ℝ) ≤ (xs.length : ℝ) := by
    apply Nat.cast_le.mpr
    exact hL.length_le_of_subset (fun z hz => (mem_full hM z).mpr (hin z hz))
  have hgood : (good.length : ℝ) / (M:ℝ)^(d*n) ∈ contents S := by
    refine ⟨M, good, hM, List.filter_sublist.nodup hx, ?_, rfl⟩
    intro z hz
    obtain ⟨hmem, hb⟩ := List.mem_filter.mp hz
    exact hg z hmem (by simpa using hb)
  apply (le_div_iff₀ hr).mpr
  apply le_trans _ (le_csSup hbdd hgood)
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_left hlen hr.le) (good_count xs bad (by omega : 0 < n) hc))
    (pow_nonneg (Nat.cast_nonneg _) _)

end Plank.Annulus

