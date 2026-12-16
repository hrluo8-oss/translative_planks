module
public import Plank.AtlasSample
public import Plank.FullCells
public import Plank.Normalize
public import Plank.ExtractReal
import Mathlib.Tactic.Linarith

/-!
# From the grid to all real directions in a cell

The parameter y is a nonzero vector in the open annulus. We work directly
with y instead of dividing by its length. Squaring the final inequality
accounts for the length of the normal, so the physical width is constant.
-/
@[expose] public section
noncomputable section
namespace Plank.Annulus
open Atlas Product

def success (d n K : ℕ) : Set (Fin n → Fin d → ℝ) :=
  {y | y ∈ domain d n ∧ ∀ a : Fin n → ℝ, ∃ x : Fin d → ℝ,
    (∑ j, x j * x j) ≤ 1 ∧ ∀ i,
      ((n.log2 : ℝ) / ((K:ℝ)*n))^2 * sqLen (y i) <
        ((∑ j, y i j * x j) - a i)^2}

private theorem real_den {M d : ℕ} {z : Fin d → ℤ} (hz : z ∈ shell d M)
    {u : Fin d → ℚ} (hu : Good u) {c : ℤ}
    (he : ∀ i, (z i:ℚ) = (c:ℚ) * u i) : (M:ℝ) ≤ 2*d*|(c:ℝ)| := by
  have h := den_bound hz hu he
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  have h₁ : ((c:ℚ).abs : ℚ) = |(c:ℚ)| := by
    rcases le_total 0 (c:ℚ) with hc|hc
    · rw [Rat.abs_of_nonneg hc,abs_of_nonneg hc]
    · rw [Rat.abs_of_nonpos hc,abs_of_nonpos hc]
  simpa only [h₁, Rat.cast_abs,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,
    Rat.cast_ofNat] using h'

private theorem scaled_gap {r t b : ℝ} (hr : 0 ≤ r) (ht : t ≤ 1) (h : r < |b|) :
    r^2 * t < b^2 := by
  apply lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg r) ht)
  have h' := mul_self_lt_mul_self hr h
  simpa only [sq,abs_mul_abs_self] using h'

theorem sphere_sample {d n K s A M : ℕ} (hd : 3 ≤ d) (hn : 0 < n) (hK : 0 < K)
    (hs : 8*d*d*d*d ≤ s) (hscale : A*4 ≤ s) (hnN : n ≤ Scale.n s)
    (hnum : n.log2 * Scale.n s ≤ s * (K*n)) (hNM : Scale.n s ≤ M)
    (hA : (2*M+1)^d ≤ A * (full d M).length) :
    ∃ bad : (Fin n → Fin d → ℤ) → Bool,
      n^2 * (draws (full d M) n).countP bad ≤ (draws (full d M) n).length ∧
      ∀ z ∈ draws (full d M) n, bad z = false → ∀ y, cube M z y →
        y ∈ success d n (8*d*d*d*d*K) := by
  have hM := Nat.lt_of_lt_of_le (Scale.n_pos s) hNM
  obtain ⟨m⟩ := Atlas.Mesh.exists_mesh s ((full d M).map direction)
  obtain ⟨c⟩ := Lattice.Cloud.exists_cloud m.Q
  obtain ⟨bad,hbad,ok⟩ := sample hd hnN hNM hscale (full d M) (full_sublist d M) hA m c
  refine ⟨bad,hbad,?_⟩
  intro z hz hh y hy
  have hy' := (mem_full hM z).mp hz y hy
  refine ⟨hy',?_⟩
  intro a
  have choose (i : Fin n) : ∃ j : Slot (Scale.n s), ∀ x : Fin d → ℝ,
      (∑ l, |x l|) ≤ 1 →
      (s:ℝ) ≤ (d:ℝ)^3 * |(Scale.n s:ℝ)*(∑ l,(direction (z i) l:ℝ)*x l) - slotValue j| →
      (n.log2:ℝ) / (((8*d*d*d*d*K:ℕ):ℝ)*n) < |(∑ l,y i l*x l) - a i| := by
    have hzi := (full_sublist d M).subset (mem_draws.mp hz i)
    have hu := direction_good hM hzi
    obtain ⟨den,_,_,he⟩ := direction_den hM hzi
    have hw (l) : |(z i l:ℝ) - (M:ℝ)*y i l| ≤ 1 := by
      obtain ⟨hl,hr⟩ := hy i l
      rw [abs_le]
      constructor <;> linarith only [hl,hr]
    exact normalize_slot hd hn hnN hNM hK hnum hs (a i) (real_den hzi hu he)
      he hw (le_of_eq (abs_of_nonneg (Nat.cast_nonneg _))) hu
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice choose
  obtain ⟨w,hw,miss⟩ := ok z hz hh j
  obtain ⟨x,hx,hl,far⟩ := extract_real hd m c hw
  refine ⟨x,hx,fun i => ?_⟩
  exact scaled_gap (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _))) (le_of_lt (hy' i).2) (hj i x hl (far _ _ (miss i)))

end Plank.Annulus
end
