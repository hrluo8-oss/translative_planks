module
public import Plank.Shells

/-!
# A logarithmic row bound on the square grid

The shell of radius k contributes at most 8W/k. Halving the range of the
harmonic sum costs at most one, which gives the bound without real logarithms.
-/

@[expose] public section

namespace Plank.Harmonic

open Plank.Shells

/-- The n-th harmonic sum, with the empty sum for n = 0. -/
def harmonic (n : Nat) : Rat :=
  ((List.range n).map fun i => 1 / ((i + 1 : Nat) : Rat)).sum

private theorem inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  apply Rat.le_of_mul_le_mul_right _ ha
  apply Rat.le_of_mul_le_mul_right _ hb
  rw [Rat.div_mul_cancel (a:=1) (b:=a) (Rat.ne_of_gt ha), Rat.mul_comm _ a,
    Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  grind

private theorem sum_map_le (xs : List Nat) (f : Nat → Rat) (b : Rat)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ (xs.length : Rat) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    change f x + (xs.map f).sum ≤ ((xs.length : Rat) + 1) * b
    grind

/-- The last n - floor(n/2) summands are each at most
1 / (floor(n/2) + 1). -/
theorem harmonic_half (n : Nat) : harmonic n ≤ harmonic (n/2) + 1 := by
  let m := n/2
  let xs := (List.range (n-m)).map (fun i => m+i)
  have hr : List.range n = List.range m ++ xs := by
    simpa only [show m + (n-m) = n by dsimp [m]; omega] using
      (List.range_add (n := m) (m := n-m))
  have hp : 0 < ((m+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have h := sum_map_le xs (fun i => 1 / ((i+1 : Nat) : Rat)) (1 / ((m+1 : Nat) : Rat))
    (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact inv_le_inv hp (Rat.natCast_le_natCast.mpr (by omega)))
  have hb : (xs.length : Rat) * (1 / ((m+1 : Nat) : Rat)) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.mul_one, Rat.one_mul]
    apply Rat.natCast_le_natCast.mpr
    simp only [xs, List.length_map, List.length_range]
    dsimp [m]
    omega
  unfold harmonic
  rw [hr, List.map_append, List.sum_append]
  exact Rat.add_le_add_left.mpr (Rat.le_trans h hb)

/-- Each dyadic block of denominators costs at most one. -/
theorem harmonic_lt_pow {n m : Nat} (h : n < 2^m) : harmonic n ≤ (m : Rat) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    have hn : n = 0 := by omega
    rw [hn]
    exact Rat.le_refl
  | succ m ih =>
    rw [Nat.pow_succ] at h
    have hhalf := ih (n := n/2) (by omega)
    rw [Rat.natCast_add]
    exact Rat.le_trans (harmonic_half n) (Rat.add_le_add_right.mpr hhalf)

theorem harmonic_le {n L : Nat} (h : n ≤ L) (hL : 0 < L) :
    harmonic n ≤ (L.log2 : Rat) + 1 := by
  have hp : L < 2^(L.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have hm := harmonic_lt_pow (n := n) (m := L.log2+1) (by omega)
  rw [Rat.natCast_add] at hm
  exact hm

private theorem scale_shells (xs : List Nat) (W : Rat) :
    (xs.map (fun k => ((8*(k+1) : Nat) : Rat) * (W / ((k+1 : Nat) : Rat)^2))).sum =
      8 * W * (xs.map (fun k => 1 / ((k+1 : Nat) : Rat))).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
  | cons k xs ih =>
    have hp : 0 < ((k+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have hs : ((8*(k+1) : Nat) : Rat) * (W / ((k+1 : Nat) : Rat)^2) =
        8 * W * (1 / ((k+1 : Nat) : Rat)) := by
      rw [Rat.natCast_mul]
      change (8:Rat) * ((k+1 : Nat) : Rat) * (W / ((k+1 : Nat) : Rat)^2) = _
      grind
    simp only [List.map_cons, List.sum_cons, hs, ih]
    grind

/-- An inverse-square bound away from a separately controlled central point
gives a logarithmic bound for the entire row. -/
theorem sum_le {L : Nat} {c : Point} (hc : c ∈ grid L) (f : Point → Rat)
    {W f0 : Rat} (hW : 0 ≤ W) (h0 : f c ≤ f0)
    (hf : ∀ x ∈ grid L, 0 < radius c x → f x ≤ W / (radius c x : Rat)^2) :
    ((grid L).map f).sum ≤ f0 + 8 * W * ((L.log2 : Rat) + 1) := by
  have hg (k : Nat) (hk : 0 < k) (_ : k < L) : 0 ≤ W / (k : Rat)^2 := by
    have hp : 0 < (k : Rat)^2 := Rat.pow_pos (Rat.natCast_pos.mpr hk)
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hW
  have hr := Shells.sum_le hc f (fun k => W / (k : Rat)^2) h0 hg hf
  rw [scale_shells] at hr
  have hL := (mem_grid.mp hc).1
  exact Rat.le_trans hr (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left (harmonic_le (n:=L-1) (L:=L) (by omega) (by omega))
      (Rat.mul_nonneg (by grind) hW)))

end Plank.Harmonic
