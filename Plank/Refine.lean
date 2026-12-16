module

public import Plank.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refining a finite family of cubes

Dividing each edge into R equal parts replaces a cube by R^(dn) distinct
cubes, all still inside the original one. This allows the mesh parameter
in a witness for the inner volume to be taken arbitrarily large.
-/

public section
namespace Plank.Annulus
open Plank.Product
variable {d n R M : ℕ}

private def digits (d n R : ℕ) : List (Fin n → Fin d → ℕ) :=
  draws (draws (List.range R) d) n

private theorem digit_lt {k : Fin n → Fin d → ℕ} (hk : k ∈ digits d n R)
    (i : Fin n) (j : Fin d) : k i j < R :=
  List.mem_range.mp (mem_draws.mp (mem_draws.mp hk i) j)

private def child (R : ℕ) (z : Fin n → Fin d → ℤ) (k : Fin n → Fin d → ℕ) :=
  fun i j => z i j * (R : ℤ) + k i j

private def subdivide (R : ℕ) (L : List (Fin n → Fin d → ℤ)) :=
  L.flatMap fun z => (digits d n R).map (child R z)

private theorem subdivide_length (R : ℕ) (L : List (Fin n → Fin d → ℤ)) :
    (subdivide R L).length = L.length * R^(d*n) := by
  have h : (digits d n R).length = R^(d*n) := by
    simp only [digits, draws_length, List.length_range, pow_mul]
  unfold subdivide
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, h, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem child_lt {a b : ℤ} {u v : ℕ} (hab : a < b) (hu : u < R) :
    a * (R : ℤ) + u < b * (R : ℤ) + v := by
  have h := mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega)
    (show (0 : ℤ) ≤ R by omega)
  rw [add_mul, one_mul] at h
  omega

private theorem subdivide_nodup {L : List (Fin n → Fin d → ℤ)} (hL : L.Nodup) (R : ℕ) :
    (subdivide R L).Nodup := by
  rw [subdivide, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro z _
    have hn : (digits d n R).Nodup := draws_nodup (draws_nodup List.nodup_range d) n
    apply List.Pairwise.map _ _ hn
    intro k l hkl e
    apply hkl
    funext i j
    simpa [child] using congrFun (congrFun e i) j
  · apply List.Pairwise.imp _ hL
    intro z w hzw x hx y hy e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    apply hzw
    funext i j
    have eq := congrFun (congrFun e i) j
    rcases lt_trichotomy (z i j) (w i j) with h | h | h
    · exact (ne_of_lt (child_lt h (digit_lt hk i j)) eq).elim
    · exact h
    · exact (ne_of_lt (child_lt h (digit_lt hl i j)) eq.symm).elim

private theorem child_subset {z : Fin n → Fin d → ℤ} {k : Fin n → Fin d → ℕ}
    (hk : k ∈ digits d n R) (hR : 0 < R) {y : Fin n → Fin d → ℝ}
    (hy : cube (M*R) (child R z k) y) : cube M z y := by
  intro i j
  have h := hy i j
  simp only [child, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hu : (k i j : ℝ) + 1 ≤ R := by
    exact_mod_cast (show k i j + 1 ≤ R from digit_lt hk i j)
  constructor
  · apply le_of_mul_le_mul_right _ hr
    linarith only [h.1, Nat.cast_nonneg (α := ℝ) (k i j)]
  · apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [h.2, hu]

/-- A content witnessed at one mesh is also attained at arbitrarily fine meshes. -/
theorem refine_content {S : Set (Fin n → Fin d → ℝ)} {b : ℝ} (hb : b ∈ contents S)
    (m₀ : ℕ) :
    ∃ (M : ℕ) (L : List (Fin n → Fin d → ℤ)), m₀ ≤ M ∧ 0 < M ∧ L.Nodup ∧
      (∀ z ∈ L, ∀ y, cube M z y → y ∈ S) ∧ b = (L.length : ℝ) / (M : ℝ)^(d*n) := by
  obtain ⟨M, L, hM, hL, hs, rfl⟩ := hb
  let R := m₀ + 1
  have hR : 0 < R := Nat.succ_pos _
  have hm : m₀ ≤ M * R := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left R hM)
  refine ⟨M * R, subdivide R L, hm, Nat.mul_pos hM hR, subdivide_nodup hL R, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨z, hz, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact hs z hz y (child_subset hk hR hy)
  · rw [subdivide_length, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow,
      mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_pos.mpr hR : (0 : ℝ) < R).ne')]

end Plank.Annulus
