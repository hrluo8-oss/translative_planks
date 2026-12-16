module

public import Plank.Annulus
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A box inside the shell

To stay away from both boundary spheres we translate a box in the
positive orthant along its first axis. Its first coordinate alone gives a
lower bound on the norm, and the sum of the coordinates gives an upper bound.
-/

@[expose] public section
noncomputable section
namespace Plank.Annulus
open Product

/-- Squared Euclidean norm in integer coordinates. -/
def energy {d : ℕ} (z : Fin d → Int) : Int :=
  ((List.finRange d).map fun i => z i * z i).sum

/-- Points with a margin δ in the squared norm after scaling by 1/M. -/
def inner (d M : ℕ) (δ : ℝ) : List (Fin d → Int) :=
  (shell d M).filter fun z => decide
    (((1 : ℝ)/4 + δ)*(M : ℝ)^2 ≤ (energy z : ℝ) ∧
      (energy z : ℝ) ≤ (1-δ)*(M : ℝ)^2)

theorem mem_inner {d M : ℕ} {δ : ℝ} {z : Fin d → Int} :
    z ∈ inner d M δ ↔ z ∈ shell d M ∧
      (((1 : ℝ)/4 + δ)*(M : ℝ)^2 ≤ (energy z : ℝ) ∧
       (energy z : ℝ) ≤ (1-δ)*(M : ℝ)^2) := by
  simp only [inner, List.mem_filter, decide_eq_true_eq]

theorem inner_sublist (d M : ℕ) (δ : ℝ) : (inner d M δ).Sublist (shell d M) :=
  List.filter_sublist

theorem inner_nodup (d M : ℕ) (δ : ℝ) : (inner d M δ).Nodup :=
  (inner_sublist d M δ).nodup (shell_nodup d M)

theorem sq_le_energy {d : ℕ} (z : Fin d → Int) (i : Fin d) : (z i)^2 ≤ energy z := by
  suffices ∀ xs : List (Fin d), 0 ≤ (xs.map fun j => z j * z j).sum ∧
      (i ∈ xs → (z i)^2 ≤ (xs.map fun j => z j * z j).sum) from
    (this (List.finRange d)).2 (by simp)
  intro xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons]
    have hj := mul_self_nonneg (z j)
    refine ⟨add_nonneg hj ih.1, fun hi => ?_⟩
    rcases List.mem_cons.mp hi with h|h
    · rw [h, pow_two]
      exact le_add_of_nonneg_right ih.1
    · exact le_trans (ih.2 h) (le_add_of_nonneg_left hj)

theorem mem_inner_iff {d M : ℕ} {δ : ℝ} {z : Fin d → Int} (hδ : 0 ≤ δ) :
    z ∈ inner d M δ ↔ ((1 : ℝ)/4 + δ)*(M : ℝ)^2 ≤ (energy z : ℝ) ∧
      (energy z : ℝ) ≤ (1-δ)*(M : ℝ)^2 := by
  rw [mem_inner]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hn := mul_nonneg hδ (sq_nonneg (M : ℝ))
  have lo : (M : ℤ)^2 ≤ 4 * energy z := by
    have hi : (M : ℝ)^2 ≤ 4 * (energy z : ℝ) := by linarith [h.1]
    exact_mod_cast hi
  have hi : energy z ≤ (M : ℤ)^2 := by
    have hh : (energy z : ℝ) ≤ (M : ℝ)^2 := by linarith [h.2]
    exact_mod_cast hh
  refine mem_shell.mpr ⟨?_, lo, hi⟩
  intro i
  have hh := le_trans (sq_le_energy z i) hi
  rw [mem_axis]
  constructor <;> nlinarith [Int.natCast_nonneg M]

private def shifted {n : ℕ} (M : ℕ) (x : Fin (n+1) → ℕ) : Fin (n+1) → ℤ :=
  fun i => (x i : ℤ) + (if i.val = 0 then ((5*M/8 : ℕ) : ℤ) else 0)

private theorem shifted_inj {n M : ℕ} {x y : Fin (n+1) → ℕ}
    (h : shifted M x = shifted M y) : x = y := by
  funext i
  have := congrFun h i
  unfold shifted at this
  omega

/-- Once the first coordinate is fixed, each remaining coordinate
contributes at most bM to the squared norm. -/
private theorem energy_upper {n M b : ℕ} {z : Fin (n+1) → ℤ} (hb : b ≤ M)
    (h₀ : 0 ≤ z 0) (h₁ : z 0 ≤ M)
    (hz : ∀ i : Fin n, 0 ≤ z i.succ ∧ z i.succ ≤ b) :
    energy z ≤ (z 0 + ((n * b : ℕ) : ℤ)) * M := by
  have tail (xs : List (Fin n)) :
      (xs.map fun i => z i.succ * z i.succ).sum ≤ ((xs.length * b : ℕ) : ℤ) * M := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Int.natCast_add,
        Int.add_mul, Int.add_comm _ ((b : ℤ) * M)]
      obtain ⟨hi, hi'⟩ := hz i
      exact Int.add_le_add (Int.mul_le_mul hi' (by omega) hi (by omega)) ih
  have h := tail (List.finRange n)
  rw [List.length_finRange] at h
  rw [energy, List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Int.add_mul]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left h₁ h₀) h

private theorem shifted_mem {M n b : ℕ} (hm : 40 ≤ M) (hb : 8 * (n+1) * b ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/32) {x : Fin (n+1) → ℕ} (hx : ∀ i, x i ≤ b) :
    shifted M x ∈ inner (n+1) M δ := by
  rw [Nat.mul_assoc, Nat.succ_mul n b] at hb
  let z := shifted M x
  have hx₀ := hx 0
  have h₀ : 0 ≤ z 0 ∧ z 0 ≤ M ∧ 3 * (M : ℤ) ≤ 5 * z 0 ∧
      4 * (z 0 + ((n * b : ℕ) : ℤ)) ≤ 3 * M := by
    simp only [z, shifted, Fin.val_zero, ite_true]
    omega
  obtain ⟨hpos, hle, hlo, hhi⟩ := h₀
  have htail := energy_upper (M := M) (b := b) (by omega) hpos hle (by
    intro i
    have := hx i.succ
    simp only [z, shifted, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Int.add_zero]
    omega)
  have hL : 9 * (M : ℝ)^2 ≤ 25 * (energy z : ℝ) := by
    have hi : 9 * (M : ℤ)^2 ≤ 25 * energy z := by
      have ht := Int.mul_le_mul hlo hlo (by omega) (by omega)
      linarith [sq_le_energy z 0]
    exact_mod_cast hi
  have hU : 4 * (energy z : ℝ) ≤ 3 * (M : ℝ)^2 := by
    have hi : 4 * energy z ≤ 3 * (M : ℤ)^2 := by
      have ht := Int.mul_le_mul_of_nonneg_right hhi (show (0 : ℤ) ≤ M by omega)
      linarith
    exact_mod_cast hi
  have hδ := mul_le_mul_of_nonneg_right hd' (sq_nonneg (M : ℝ))
  apply (mem_inner_iff hd).mpr
  change ((1:ℝ)/4 + δ)*(M : ℝ)^2 ≤ (energy z : ℝ) ∧
      (energy z : ℝ) ≤ (1-δ)*(M : ℝ)^2
  constructor <;> linarith [sq_nonneg (M : ℝ)]

theorem inner_box_count (d M b : ℕ) (hd : 0 < d) (hm : 40 ≤ M) (hb : 8 * d * b ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/32) :
    (b+1)^d ≤ (inner d M δ).length := by
  cases d with
  | zero => omega
  | succ n =>
    let xs := draws (List.range (b+1)) (n+1)
    have hn : (xs.map (shifted M)).Nodup :=
      List.Pairwise.map _ (fun _ _ h e => h (shifted_inj e)) (draws_nodup List.nodup_range _)
    have hs : xs.map (shifted M) ⊆ inner (n+1) M δ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      apply shifted_mem hm hb hδ hδ'
      intro i
      exact Nat.le_of_lt_succ (List.mem_range.mp (mem_draws.mp hx i))
    simpa only [xs, List.length_map, draws_length, List.length_range] using
      hn.length_le_of_subset hs

/-- A fixed proportion of the cube lies in the inner shell, uniformly in δ. -/
theorem inner_count (d : ℕ) (hd : 3 ≤ d) :
    ∃ A M₀ : ℕ, 0 < A ∧ 0 < M₀ ∧ ∀ M ≥ M₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1/32 →
      (2*M+1)^d ≤ A * (inner d M δ).length := by
  refine ⟨(16*d)^d, 40, Nat.pow_pos (by omega), by decide, ?_⟩
  intro M hM δ hδ hδ'
  have h := Nat.lt_mul_div_succ M (show 0 < 8*d by omega)
  have hside : 2*M+1 ≤ 16*d*(M/(8*d)+1) := by
    rw [show 16*d = 2*(8*d) by omega, Nat.mul_assoc]
    omega
  have hp := Nat.pow_le_pow_left hside d
  rw [Nat.mul_pow] at hp
  exact Nat.le_trans hp (Nat.mul_le_mul_left _
    (inner_box_count d M _ (by omega) hM (Nat.mul_div_le M (8*d)) hδ.le hδ'))

end Plank.Annulus
