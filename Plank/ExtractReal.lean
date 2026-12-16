module
public import Plank.Embed
public import Plank.AtlasMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading missed strips in real coordinates

One point of the tensor product represents a single real point for every
normal and every grid slot. The common scale cancels from all the inequalities.
-/
public section
noncomputable section
namespace Plank.Atlas
open Plank.Lattice Plank.Scale

variable {d s : ℕ} {us : List (Fin d → Rat)}

private theorem strip_abs {u : Fin d → Rat} {w : Axis d → Z} {a r : Rat}
    (h : strip u a r w = false) :
    (r : ℝ) ≤ |(projection u w : ℝ) - (a : ℝ)| := by
  have hb := of_decide_eq_false h
  by_cases hl : a - r ≤ projection u w
  · have ht : a + r ≤ projection u w := le_of_not_gt (fun h' => hb ⟨hl, h'⟩)
    have hh := (Rat.cast_le (K := ℝ)).mpr ht
    rw [Rat.cast_add] at hh
    exact le_trans (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hh)) (le_abs_self _)
  · have hh := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hl)
    rw [Rat.cast_sub] at hh
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

private theorem clear_scale (D d n s v a : ℝ) (hD : 0 < D) (hd : 0 ≤ d)
    (h : 4 * D * (s + 2) ≤
      |(4 * d * d * d) * (D * n) * v - 4 * d^3 * D * a|) :
    s ≤ d^3 * |n * v - a| := by
  have hp : 0 < 4 * D := mul_pos (by norm_num) hD
  rw [show (4*d*d*d)*(D*n)*v - 4*d^3*D*a = 4*D*(d^3*(n*v-a)) by ring,
    abs_mul, abs_of_pos hp, abs_mul, abs_of_nonneg (pow_nonneg hd 3)] at h
  exact le_trans (by linarith : s ≤ s + 2) (le_of_mul_le_mul_left h hp)

/-- A real point witnesses all the grid misses of a fixed tensor sample. -/
theorem extract_real (hd : 3 ≤ d) (m : Mesh s us) (c : Cloud m.Q)
    {w : Axis d → Z} (hw : w ∈ tensor d c.points) :
    ∃ x : Fin d → ℝ, (∑ i, x i * x i) ≤ 1 ∧ (∑ i, |x i|) ≤ 1 ∧
      ∀ (u : Fin d → Rat) (j : Slot (n s)),
        strip u (4 * (d:Rat)^3 * m.D * slotValue j) m.r w = false →
          (s : ℝ) ≤ (d : ℝ)^3 * |(n s : ℝ) * (∑ i, (u i : ℝ) * x i) - slotValue j| := by
  obtain ⟨x, hx, hx', he⟩ := embed hd m.Q_pos c hw
  refine ⟨x, hx, hx', ?_⟩
  intro u j h
  have hab := strip_abs h
  apply clear_scale (m.D : ℝ) _ _ _ _ _ (Nat.cast_pos.mpr m.pos) (Nat.cast_nonneg d)
  simpa only [he, Mesh.Q, Nat.cast_mul, Mesh.r, latticeRadius, slotValue, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub] using hab

end Plank.Atlas
