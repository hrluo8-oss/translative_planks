module

public import Plank.InnerShell
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-open cells in the annulus

Rounding down each coordinate of My changes its square by at most 3M.
For large M the total error is less than δM², so the cells with a margin
δ lie inside the annulus and cover the points with margin 2δ.
-/

@[expose] public section
noncomputable section
namespace Plank.Annulus
variable {d M : ℕ} {z z' : Fin d → ℤ} {y : Fin d → ℝ}

def cell (M : ℕ) (z : Fin d → ℤ) (y : Fin d → ℝ) : Prop :=
  ∀ i, (z i : ℝ) ≤ M * y i ∧ (M : ℝ) * y i < (z i : ℝ) + 1

def sqLen (y : Fin d → ℝ) : ℝ := ∑ i, y i * y i

theorem cell_iff : cell M z y ↔ z = (fun i => ⌊(M : ℝ) * y i⌋) := by
  constructor
  · intro h
    exact funext fun i => (Int.floor_eq_iff.mpr (h i)).symm
  · rintro rfl
    exact fun _ => Int.floor_eq_iff.mp rfl

theorem cell_unique (h : cell M z y) (h' : cell M z' y) : z = z' :=
  (cell_iff.mp h).trans (cell_iff.mp h').symm

private theorem error_one {a b m : ℝ} (hm : 1 ≤ m) (ha : -m ≤ a ∧ a ≤ m)
    (hb : a ≤ b ∧ b < a + 1) : |b * b - a * a| ≤ 3 * m := by
  have h₁ : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |b + a| ≤ 3 * m := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show b*b - a*a = (b-a)*(b+a) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (by simpa using h₂)

private theorem energy_real (z : Fin d → ℤ) :
    (energy z : ℝ) = ∑ i, (z i : ℝ) * z i := by
  simp only [energy, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
    Fin.sum_univ_def]

private theorem cell_error (hm : 1 ≤ (M : ℝ)) (hz : ∀ i, z i ∈ axis M)
    (h : cell M z y) :
    |sqLen y * (M : ℝ)^2 - (energy z : ℝ)| ≤ (d : ℝ) * (3 * M) := by
  rw [sqLen, Finset.sum_mul, energy_real, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcoord (i : Fin d) :
      |y i * y i * (M : ℝ)^2 - (z i : ℝ) * z i| ≤ 3 * (M : ℝ) := by
    rw [show y i * y i * (M : ℝ)^2 = (M * y i) * (M * y i) by ring]
    exact error_one hm (by exact_mod_cast mem_axis.mp (hz i)) (h i)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

private theorem floor_axis (hy : sqLen y ≤ 1) (i : Fin d) :
    ⌊(M : ℝ) * y i⌋ ∈ axis M := by
  have hyi : y i * y i ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => y j * y j)
      (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)) hy
  have hb : |y i| ≤ 1 := abs_le_of_sq_le_sq (by simpa [sq] using hyi) zero_le_one
  have hM : |(M : ℝ) * y i| ≤ M := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hb
  obtain ⟨hl, hu⟩ := abs_le.mp hM
  apply mem_axis.mpr
  constructor
  · apply Int.le_floor.mpr
    simpa using hl
  · exact_mod_cast (Int.floor_le _).trans hu

/-- Fine grid cells lie inside the annulus and cover a slightly smaller annulus. -/
theorem cells (d : ℕ) (hd : 3 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀,
      (∀ z ∈ inner d M δ, ∀ y, cell M z y → 1/4 < sqLen y ∧ sqLen y < 1) ∧
      (∀ y : Fin d → ℝ, 1/4 + 2*δ ≤ sqLen y → sqLen y ≤ 1 - 2*δ →
        ∃ z ∈ inner d M δ, cell M z y) := by
  obtain ⟨M₀, h₀⟩ := exists_nat_gt (3 * (d : ℝ) / δ)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < M₀ := Nat.cast_pos.mp ((div_pos (by linarith) hδ).trans h₀)
  refine ⟨M₀, hpos, ?_⟩
  intro M hM
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hp : 0 < (M : ℝ) := zero_lt_one.trans_le hm
  have hsq := pow_pos hp 2
  have he : (d : ℝ) * (3 * M) < δ * (M : ℝ)^2 := by
    have h := (div_lt_iff₀ hδ).mp (h₀.trans_le (Nat.cast_le.mpr hM))
    linarith only [mul_lt_mul_of_pos_right h hp]
  constructor
  · intro z hz y h
    obtain ⟨hs, hl, hu⟩ := mem_inner.mp hz
    have he' := abs_lt.mp ((cell_error hm (mem_shell.mp hs).1 h).trans_lt he)
    exact ⟨lt_of_mul_lt_mul_right (by linarith only [he'.1, hl]) hsq.le,
      lt_of_mul_lt_mul_right (by linarith only [he'.2, hu]) hsq.le⟩
  · intro y hl hu
    let z := fun i => ⌊(M : ℝ) * y i⌋
    have hc : cell M z y := cell_iff.mpr rfl
    have hz : ∀ i, z i ∈ axis M := fun i => floor_axis (by linarith) i
    have he' := abs_lt.mp ((cell_error hm hz hc).trans_lt he)
    refine ⟨z, (mem_inner_iff hδ.le).mpr ⟨?_, ?_⟩, hc⟩
    · linarith only [he'.2, mul_le_mul_of_nonneg_right hl hsq.le]
    · linarith only [he'.1, mul_le_mul_of_nonneg_right hu hsq.le]

end Plank.Annulus
