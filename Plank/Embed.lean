module

public import Plank.TensorLocal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Embedding the product cloud in the real unit ball

Each ordered pair (p,j) sends its first lattice coordinate to j and its
third to p. The two contributions add even when p = j. After a common
rescaling every coordinate has absolute value at most 1/d.
-/

public section
noncomputable section
namespace Plank.Atlas
open Plank.Lattice
variable {d Q : ℕ}

private def coord (w : Axis d → Z) (as : List (Axis d)) (i : Fin d) : ℝ :=
  (as.map fun a => (if i = a.2 then ((w a).x : ℝ) else 0) +
    (if i = a.1 then ((w a).z : ℝ) else 0)).sum

private theorem coord_dot (w : Axis d → Z) (u : Fin d → ℚ) (as : List (Axis d)) :
    (((as.map (fun a => proj (plane u a.1 a.2) (w a))).sum : ℚ) : ℝ) =
      ∑ i, (u i : ℝ) * coord w as i := by
  induction as with
  | nil => simp [coord]
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, Rat.cast_add, ih]
    simp [coord, proj, mul_add, mul_ite, Finset.sum_add_distrib]

private theorem abs_entry {z : ℤ} (h : z.natAbs ≤ 2 * Q) (P : Prop) [Decidable P] :
    |if P then (z : ℝ) else 0| ≤ 2 * (Q : ℝ) := by
  split
  · apply abs_le.mpr
    have hlo : -((2 : ℤ) * Q) ≤ z := by omega
    have hhi : z ≤ (2 : ℤ) * Q := by omega
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)

private theorem coord_abs (w : Axis d → Z) (hw : ∀ a, w a ∈ box Q)
    (as : List (Axis d)) (i : Fin d) :
    |coord w as i| ≤ (as.length : ℝ) * (4 * Q) := by
  induction as with
  | nil => simp [coord]
  | cons a as ih =>
    have ha := mem_box.mp (hw a)
    unfold coord at ih ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_entry ha.1 (i = a.2)) (abs_entry ha.2.2 (i = a.1)))) ih).trans ?_
    exact le_of_eq (by ring)

/-- One real point represents all the rational projections of a product draw. -/
theorem embed (hd : 3 ≤ d) (hQ : 0 < Q) (c : Cloud Q) {w : Axis d → Z}
    (hw : w ∈ tensor d c.points) :
    ∃ x : Fin d → ℝ, (∑ i, x i * x i) ≤ 1 ∧ (∑ i, |x i|) ≤ 1 ∧
      ∀ u : Fin d → Rat, (projection u w : ℝ) =
        (4 * (d : ℝ) * d * d) * Q * ∑ i, (u i : ℝ) * x i := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  let s := (4 * (d : ℝ) * d * d) * Q
  have hs : 0 < s := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hd0) hd0) hd0)
    (Nat.cast_pos.mpr hQ)
  let x (i : Fin d) := coord w (indices d) i / s
  have hx (i : Fin d) : |x i| ≤ 1 / (d : ℝ) := by
    unfold x
    rw [abs_div, abs_of_pos hs]
    apply (div_le_div_iff₀ hs hd0).mpr
    have hb := coord_abs w (fun a => c.subset _ (tensor_mem hw a)) (indices d) i
    rw [indices_length, Nat.cast_mul] at hb
    refine (mul_le_mul_of_nonneg_right hb hd0.le).trans (le_of_eq ?_)
    unfold s
    ring
  have hsum : (∑ i, |x i|) ≤ 1 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  refine ⟨x, ?_, hsum, ?_⟩
  · refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum
    have hi : |x i| ≤ 1 := (hx i).trans (div_le_self zero_le_one hd1)
    rw [← sq, ← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  · intro u
    rw [projection, coord_dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (u i : ℝ) * coord w (indices d) i = s * ((u i : ℝ) * (coord w (indices d) i / s))
    field_simp

end Plank.Atlas
