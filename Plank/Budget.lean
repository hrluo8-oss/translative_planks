module
public import Plank.Sampling

/-! # One overlap estimate suffices for all surviving sets -/
@[expose] public section
namespace Plank
open Sampling

variable {α : Type u} [DecidableEq α]

/-- All pair costs are measured in units of the squared threshold. -/
def pairCost (full : List α) (c : α → α → Rat) (t : Rat) (i : α) : Rat :=
  ((full.erase i).map fun j => c i j ^ 2).sum / t ^ 2

omit [DecidableEq α] in
private theorem sum_sub {ys xs : List α} (h : ys.Sublist xs) (f : α → Rat)
    (hn : ∀ i, 0 ≤ f i) : (ys.map f).sum ≤ (xs.map f).sum := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hn a
    grind
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem pair_nonneg (full : List α) (c : α → α → Rat) {t : Rat}
    (ht : 0 < t) (i : α) : 0 ≤ pairCost full c t i := by
  unfold pairCost
  have hpos : 0 < t ^ 2 := Rat.pow_pos ht
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_lt hpos).symm]
  suffices ∀ xs : List α, 0 ≤ (xs.map fun j => c i j ^ 2).sum from this _
  intro xs
  induction xs with
  | nil => exact Rat.le_refl
  | cons j xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Lean.Grind.OrderedRing.sq_nonneg (a := c i j)
    grind

theorem retention_cost {full S : List α} {β : Rat} (hb : 0 ≤ β)
    (hn : full.Nodup) (hs : S.Sublist full) :
    (full.map (retain (fun i => decide (i ∈ S)) (fun _ => β))).sum
      ≤ p * (S.length : Rat) + (full.length : Rat) * β := by
  induction hs with
  | slnil => simp; grind
  | @cons l₁ l₂ i hs ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hn
    have ho : i ∉ l₁ := fun h => hi (hs.subset h)
    have := ih hnd
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    rw [show retain (fun j => decide (j ∈ l₁)) (fun _ => β) i = β by simp [retain, ho]]
    grind
  | @cons_cons l₁ l₂ i hs ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hn
    have htail : l₂.map (retain (fun j => decide (j ∈ i :: l₁)) (fun _ => β)) =
        l₂.map (retain (fun j => decide (j ∈ l₁)) (fun _ => β)) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ i := by intro e; exact hi (e ▸ hj)
      simp [retain,hne]
    have := ih hnd
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    rw [htail, show retain (fun j => decide (j ∈ i :: l₁)) (fun _ => β) i = p by simp [retain]]
    grind

theorem sampling_budget {full S : List α} {β t : Rat} {c : α → α → Rat}
    (hb : 0 ≤ β) (ht : 0 < t) (hn : full.Nodup) (hs : S.Sublist full)
    (h : p * (S.length : Rat) + (full.length : Rat) * β +
      (full.map (pairCost full c t)).sum ≤ (S.length : Rat) / 11) :
    (full.map (retain (fun i => decide (i ∈ S)) (fun _ => β))).sum +
      (S.map (pairCost full c t)).sum ≤ (S.length : Rat) / 11 :=
  Rat.le_trans (Lean.Grind.OrderedAdd.add_le_add (retention_cost hb hn hs)
    (sum_sub hs _ (pair_nonneg full c ht))) h

end Plank
