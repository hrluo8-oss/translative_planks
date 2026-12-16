module
public import Plank.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cells entirely contained in the annulus

For fine enough meshes the full cells include every cell from the inner
shell with margin 1/32. In the product, a cube lies in the domain exactly
when it is a product of full cells.
-/

@[expose] public section
noncomputable section
namespace Plank.Annulus
variable {d M n : ℕ}

def full (d M : ℕ) : List (Fin d → ℤ) := by
  classical
  exact (shell d M).filter fun z =>
    decide (∀ y, cell M z y → 1/4 < sqLen y ∧ sqLen y < 1)

theorem full_sublist (d M : ℕ) : (full d M).Sublist (shell d M) :=
  List.filter_sublist

theorem full_nodup (d M : ℕ) : (full d M).Nodup :=
  (full_sublist d M).nodup (shell_nodup d M)

theorem full_upper (d M : ℕ) : (full d M).length ≤ (2*M+1)^d := by
  simpa only [Product.draws_length, axis_length] using
    ((full_sublist d M).trans (shell_sublist d M)).length_le

theorem full_iff {z : Fin d → ℤ} :
    z ∈ full d M ↔ z ∈ shell d M ∧ ∀ y, cell M z y → 1/4 < sqLen y ∧ sqLen y < 1 := by
  classical
  simp only [full, List.mem_filter, decide_eq_true_eq]

/-- A fixed proportion of all cells in the bounding cube lie in the annulus. -/
theorem full_count (d : ℕ) (hd : 3 ≤ d) :
    ∃ A M₀ : ℕ, 0 < A ∧ 0 < M₀ ∧ ∀ M ≥ M₀, (2*M+1)^d ≤ A * (full d M).length := by
  have hδ : (0 : ℝ) < 1/32 := by norm_num
  obtain ⟨A, K, ha, hk, hc⟩ := inner_count d hd
  obtain ⟨J, _, hJ⟩ := cells d hd _ hδ
  refine ⟨A, max K J, ha, lt_of_lt_of_le hk (le_max_left _ _), ?_⟩
  intro M hM
  have hi : inner d M (1/32) ⊆ full d M := by
    intro z hz
    exact full_iff.mpr ⟨(mem_inner.mp hz).1, (hJ M (by omega)).1 z hz⟩
  exact (hc M (by omega) _ hδ le_rfl).trans
    (Nat.mul_le_mul_left A ((inner_nodup _ _ _).length_le_of_subset hi))

/-- The lower corner belongs to each half-open cell. -/
def corner (M : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℝ := (z i : ℝ) / (M : ℝ)

private theorem corner_mul (hM : 0 < M) (z : Fin d → ℤ) (i : Fin d) :
    (M : ℝ) * corner M z i = (z i : ℝ) := by
  rw [corner, mul_comm, div_mul_cancel₀ _ (Nat.cast_pos.mpr hM).ne']

theorem corner_mem (hM : 0 < M) (z : Fin d → ℤ) : cell M z (corner M z) := by
  intro i
  rw [corner_mul hM]
  exact ⟨le_rfl, lt_add_one _⟩

theorem corner_energy (hM : 0 < M) (z : Fin d → ℤ) :
    sqLen (corner M z) * (M : ℝ)^2 = (energy z : ℝ) := by
  have he : (energy z : ℝ) = ∑ i, (z i : ℝ) * z i := by
    simp only [energy, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
      Fin.sum_univ_def]
  rw [sqLen, Finset.sum_mul, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [show corner M z i * corner M z i * (M : ℝ)^2 =
    ((M : ℝ) * corner M z i) * ((M : ℝ) * corner M z i) by ring, corner_mul hM]

/-- The shell constraint follows by testing the lower corner. -/
theorem mem_full_cell (hM : 0 < M) (z : Fin d → ℤ) :
    z ∈ full d M ↔ ∀ y, cell M z y → 1/4 < sqLen y ∧ sqLen y < 1 := by
  rw [full_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨hl, hu⟩ := h _ (corner_mem hM z)
  suffices z ∈ inner d M 0 from (mem_inner.mp this).1
  rw [mem_inner_iff le_rfl, add_zero, sub_zero, ← corner_energy hM]
  exact ⟨mul_le_mul_of_nonneg_right hl.le (sq_nonneg _),
    mul_le_mul_of_nonneg_right hu.le (sq_nonneg _)⟩

/-- A cube lies in the product domain exactly when each factor is a full cell. -/
theorem mem_full (hM : 0 < M) (z : Fin n → Fin d → ℤ) :
    z ∈ Product.draws (full d M) n ↔ ∀ y, cube M z y → y ∈ domain d n := by
  rw [Product.mem_draws]
  constructor
  · intro h y hy i
    exact (mem_full_cell hM (z i)).mp (h i) (y i) (hy i)
  · intro h i
    apply (mem_full_cell hM (z i)).mpr
    intro x hx
    let y := fun j => if j = i then x else corner M (z j)
    have hc : cube M z y := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [y] using hx
      · simpa [y, hj] using corner_mem hM (z j)
    simpa [y] using h y hc i

end Plank.Annulus
