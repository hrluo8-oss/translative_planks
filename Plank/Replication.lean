module
public import Plank.Sampling

/-!
# Realizing rational point masses by repetitions

Clear every denominator at once and replace each occurrence of a point by
its integer number of copies. This gives one list that works for every test
function, including functions chosen after the list has been constructed.
-/

public section

namespace Plank.Replication

open Plank.Sampling

variable {X : Type u}

private theorem clear_one (a : Rat) (ha : 0 ≤ a) :
    (a.den : Rat) * a = (a.num.toNat : Rat) := by
  have he := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at he
  rw [← Rat.intCast_natCast a.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)]
  calc
    _ = a * (a.den : Rat) := Rat.mul_comm _ _
    _ = ((a.num : Rat) / a.den) * a.den := congrArg (· * (a.den : Rat)) he.symm
    _ = _ := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr a.den_pos))

/-- Each occurrence has a natural multiplicity for one common denominator. -/
theorem multiplicities (xs : List X) (w : X → Rat) (hw : ∀ x ∈ xs, 0 ≤ w x) :
    ∃ D : Nat, 0 < D ∧ ∀ x ∈ xs, ∃ m : Nat, (D : Rat) * w x = (m : Rat) := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons x xs ih =>
    obtain ⟨D, hD, hm⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
    refine ⟨D * (w x).den, Nat.mul_pos hD (w x).den_pos, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨D * (w y).num.toNat, ?_⟩
      rw [Rat.natCast_mul, Rat.mul_assoc, clear_one (w y) (hw y List.mem_cons_self),
        Rat.natCast_mul]
    · obtain ⟨m, h⟩ := hm y hy
      refine ⟨(w x).den * m, ?_⟩
      rw [Nat.mul_comm D, Rat.natCast_mul, Rat.mul_assoc, h, Rat.natCast_mul]

private theorem sum_copies (m : Nat) (c : Rat) :
    (List.replicate m c).sum = (m : Rat) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Rat.natCast_add]
    grind

/-- Zero masses contribute no copies. Repetitions already in xs count separately. -/
theorem replicate_weights (xs : List X) (w : X → Rat) {D : Nat}
    (hw : ∀ x ∈ xs, 0 ≤ w x)
    (hm : ∀ x ∈ xs, ∃ m : Nat, (D : Rat) * w x = (m : Rat)) :
    ∃ ys : List X, (∀ y ∈ ys, y ∈ xs ∧ 0 < w y) ∧
      ∀ f : X → Rat, (ys.map f).sum = (D : Rat) * weighted xs w f := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp [weighted]⟩
  | cons x xs ih =>
    obtain ⟨m, hx⟩ := hm x List.mem_cons_self
    obtain ⟨ys, hys, hsum⟩ := ih
      (fun y hy => hw y (List.mem_cons_of_mem x hy))
      (fun y hy => hm y (List.mem_cons_of_mem x hy))
    refine ⟨List.replicate m x ++ ys, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hne, heq⟩ := List.mem_replicate.mp hy
        subst y
        refine ⟨List.mem_cons_self, ?_⟩
        have hzero := hw x List.mem_cons_self
        have hpos : 0 < (m : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
        by_cases he : w x = 0
        · rw [he, Rat.mul_zero] at hx
          grind
        · grind
      · obtain ⟨hy, hp⟩ := hys y hy
        exact ⟨List.mem_cons_of_mem x hy, hp⟩
    · intro f
      rw [List.map_append, List.map_replicate, List.sum_append, sum_copies, hsum, ← hx]
      unfold weighted
      rw [List.map_cons, List.sum_cons]
      grind

private theorem sum_one (ys : List X) :
    (ys.map fun _ => (1 : Rat)).sum = (ys.length : Rat) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add]
    grind

/-- A rational probability distribution on a list is the uniform distribution
on another nonempty list supported on the points of positive mass. -/
theorem exists_list (xs : List X) (w : X → Rat)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hn : (xs.map w).sum = 1) :
    ∃ ys : List X, ys ≠ [] ∧ (∀ y ∈ ys, y ∈ xs ∧ 0 < w y) ∧
      ∀ f : X → Rat, (ys.map f).sum = (ys.length : Rat) * weighted xs w f := by
  obtain ⟨D, hD, hm⟩ := multiplicities xs w hw
  obtain ⟨ys, hs, he⟩ := replicate_weights xs w hw hm
  have hlen := he (fun _ => 1)
  rw [sum_one, weighted_const, hn, Rat.one_mul, Rat.mul_one] at hlen
  have hsize : ys.length = D := Rat.natCast_inj.mp hlen
  refine ⟨ys, List.ne_nil_of_length_pos (by omega), hs, ?_⟩
  intro f
  rw [hlen]
  exact he f

end Plank.Replication
