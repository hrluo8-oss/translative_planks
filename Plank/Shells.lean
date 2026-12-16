module
public import Std

/-!
# Counting square shells in the direction grid

For the maximum of the two coordinate distances, the shell of radius k > 0
has at most 8k points. The count also holds at the boundary of the grid.
-/

@[expose] public section

namespace Plank.Shells

abbrev Point := Nat × Nat

/-- All lattice points in the half-open square of side L. -/
def grid (L : Nat) : List Point :=
  (List.range L).flatMap (fun i => (List.range L).map (fun j => (i,j)))

theorem grid_length (L : Nat) : (grid L).length = L * L := by
  unfold grid
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate_nat]

theorem mem_grid {L : Nat} {x : Point} : x ∈ grid L ↔ x.1 < L ∧ x.2 < L := by
  obtain ⟨i,j⟩ := x
  simp [grid]

theorem grid_nodup (L : Nat) : (grid L).Nodup := by
  unfold grid List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h heq => h (congrArg Prod.snd heq)) List.nodup_range
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro i j hne x hx y hy heq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst heq)

/-- Absolute difference, expressed using natural number subtraction. -/
def axisDist (i x : Nat) : Nat := (x - i) + (i - x)

def radius (c x : Point) : Nat := max (axisDist c.1 x.1) (axisDist c.2 x.2)

def shell (L : Nat) (c : Point) (k : Nat) : List Point :=
  (grid L).filter (fun x => decide (radius c x = k))

theorem mem_shell {L k : Nat} {c x : Point} :
    x ∈ shell L c k ↔ x ∈ grid L ∧ radius c x = k := by
  simp [shell]

theorem shell_nodup (L : Nat) (c : Point) (k : Nat) : (shell L c k).Nodup :=
  List.Nodup.sublist List.filter_sublist (grid_nodup _)

theorem radius_zero {c x : Point} : radius c x = 0 ↔ x = c := by
  unfold radius axisDist
  constructor
  · intro h
    exact Prod.ext (by omega) (by omega)
  · intro h
    subst x
    omega

theorem radius_lt {L : Nat} {c x : Point} (hc : c ∈ grid L) (hx : x ∈ grid L) :
    radius c x < L := by
  rw [mem_grid] at hc hx
  unfold radius axisDist
  omega

theorem shell_zero {L : Nat} {c : Point} (hc : c ∈ grid L) : shell L c 0 = [c] := by
  have hm : c ∈ shell L c 0 := mem_shell.mpr ⟨hc, radius_zero.mpr rfl⟩
  have hsub : shell L c 0 ⊆ [c] := by
    intro x hx
    exact List.mem_singleton.mpr (radius_zero.mp (mem_shell.mp hx).2)
  have hs := (shell_nodup L c 0).length_le_of_subset hsub
  have hp := List.length_pos_of_mem hm
  rw [List.length_singleton] at hs
  obtain ⟨x, heq⟩ := List.length_eq_one_iff.mp (show (shell L c 0).length = 1 by omega)
  rw [heq] at hm ⊢
  rw [List.mem_singleton.mp hm]

/-- Count the two vertical sides with their endpoints, then the two
horizontal sides without their endpoints. Truncation at zero may duplicate
some candidates, which causes no problem for an upper bound. -/
private def sides (c : Point) (k : Nat) : List Point :=
  (List.range (2*k + 1)).map (fun t => (c.1 - k, c.2 + t - k)) ++
  ((List.range (2*k + 1)).map (fun t => (c.1 + k, c.2 + t - k)) ++
  ((List.range (2*k - 1)).map (fun t => (c.1 + t + 1 - k, c.2 - k)) ++
   (List.range (2*k - 1)).map (fun t => (c.1 + t + 1 - k, c.2 + k))))

private theorem shell_subset (L : Nat) (c : Point) (k : Nat) :
    shell L c k ⊆ sides c k := by
  intro x hx
  have hr := (mem_shell.mp hx).2
  unfold radius axisDist at hr
  simp only [sides, List.mem_append, List.mem_map, List.mem_range]
  by_cases h : (x.1 - c.1) + (c.1 - x.1) = k
  · have ht : x.2 + k - c.2 < 2*k + 1 := by omega
    rcases show x.1 = c.1 - k ∨ x.1 = c.1 + k by omega with ha | ha
    · exact .inl ⟨_, ht, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · exact .inr (.inl ⟨_, ht, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩)
  · have ht : x.1 + k - c.1 - 1 < 2*k - 1 := by omega
    rcases show x.2 = c.2 - k ∨ x.2 = c.2 + k by omega with ha | ha
    · exact .inr (.inr (.inl ⟨_, ht, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩))
    · exact .inr (.inr (.inr ⟨_, ht, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩))

theorem shell_length_le (L : Nat) (c : Point) {k : Nat} (hk : 0 < k) :
    (shell L c k).length ≤ 8*k := by
  apply Nat.le_trans ((shell_nodup _ _ _).length_le_of_subset (shell_subset L c k))
  simp only [sides, List.length_append, List.length_map, List.length_range]
  omega

private theorem sum_map_le (xs : List Point) (f : Point → Rat) (b : Rat)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ (xs.length : Rat) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    change f x + (xs.map f).sum ≤ ((xs.length : Rat) + 1) * b
    grind

theorem shell_sum_le (L : Nat) (c : Point) (f : Point → Rat) {k : Nat} (hk : 0 < k)
    {b : Rat} (hb : 0 ≤ b) (h : ∀ x ∈ shell L c k, f x ≤ b) :
    ((shell L c k).map f).sum ≤ ((8*k : Nat) : Rat) * b :=
  Rat.le_trans (sum_map_le _ _ _ h)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (shell_length_le L c hk)) hb)

private theorem split_ball (xs : List Point) (c : Point) (f : Point → Rat) (r : Nat) :
    ((xs.filter (fun x => decide (radius c x ≤ r+1))).map f).sum =
      ((xs.filter (fun x => decide (radius c x ≤ r))).map f).sum +
      ((xs.filter (fun x => decide (radius c x = r+1))).map f).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    by_cases h : radius c x ≤ r
    · have h₁ : radius c x ≤ r + 1 := by omega
      have h₂ : radius c x ≠ r + 1 := by omega
      simp only [List.filter_cons, h, h₁, h₂, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true, List.map_cons, List.sum_cons, ih]
      grind
    · by_cases he : radius c x = r + 1
      · have h₁ : radius c x ≤ r + 1 := by omega
        have ht : decide (radius c x = r + 1) = true := decide_eq_true he
        simp only [List.filter_cons, h, h₁, ht, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.sum_cons, ih]
        grind
      · have h₁ : ¬radius c x ≤ r + 1 := by omega
        simp only [List.filter_cons, h, h₁, he, decide_false, ↓reduceIte,
          Bool.false_eq_true, ih]

/-- Sum a radial majorant over the square. The center has its own bound,
so the majorant is never evaluated at zero. Only the majorant needs to be
nonnegative. The function f itself may have either sign. -/
theorem sum_le {L : Nat} {c : Point} (hc : c ∈ grid L)
    (f : Point → Rat) (g : Nat → Rat) {f0 : Rat} (h0 : f c ≤ f0)
    (hg : ∀ k, 0 < k → k < L → 0 ≤ g k)
    (hf : ∀ x ∈ grid L, 0 < radius c x → f x ≤ g (radius c x)) :
    ((grid L).map f).sum ≤ f0 +
      ((List.range (L-1)).map fun k => ((8*(k+1) : Nat) : Rat) * g (k+1)).sum := by
  have aux (r : Nat) (hr : r < L) :
      (((grid L).filter (fun x => decide (radius c x ≤ r))).map f).sum ≤
        f0 + ((List.range r).map fun k => ((8*(k+1) : Nat) : Rat) * g (k+1)).sum := by
    induction r with
    | zero =>
      have h : (grid L).filter (fun x => decide (radius c x ≤ 0)) = [c] := by
        simpa only [Nat.le_zero_eq, shell] using shell_zero hc
      simpa only [h, List.map_cons, List.map_nil, List.sum_singleton, List.range_zero,
        List.sum_nil, Rat.add_zero] using h0
    | succ r ih =>
      have hi := ih (by omega)
      have hm := shell_sum_le L c f (Nat.zero_lt_succ r) (hg _ (Nat.zero_lt_succ r) hr)
        (by
          intro x hx
          obtain ⟨hm, he⟩ := mem_shell.mp hx
          have hv := hf x hm (by omega)
          rw [he] at hv
          exact hv)
      unfold shell at hm
      rw [split_ball, List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_singleton]
      grind
  have hL := (mem_grid.mp hc).1
  have h := aux (L-1) (by omega)
  have hall : (grid L).filter (fun x => decide (radius c x ≤ L-1)) = grid L := by
    apply List.filter_eq_self.mpr
    intro x hx
    have hr := radius_lt hc hx
    exact decide_eq_true (by omega)
  rw [hall] at h
  exact h

end Plank.Shells
