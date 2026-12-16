module

public import Plank.Product

/-!
# Shortening an independent sample

An exceptional prefix has no good completion. Each occurrence in the product
list has exactly the same number of completions, even for lists with repeats.
-/

public section
namespace Plank
open Product

private theorem count_rows {D X Y : Type} (us : List D)
    (f : D → List X) (g : D → List Y) (p : X → Bool) (q : Y → Bool) (k : Nat)
    (h : ∀ u ∈ us, (f u).countP p * k ≤ (g u).countP q) :
    (us.flatMap f).countP p * k ≤ (us.flatMap g).countP q := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append,
      Nat.add_mul]
    exact Nat.add_le_add (h u List.mem_cons_self)
      (ih fun v hv => h v (List.mem_cons_of_mem u hv))

private theorem count_extensions {D : Type} (us : List D) {n m : Nat} (h : n ≤ m) :
    ∀ (p : (Fin n → D) → Bool) (q : (Fin m → D) → Bool),
      (∀ y ∈ draws us m, p (fun i => y (Fin.castLE h i)) = true → q y = true) →
      (draws us n).countP p * us.length ^ (m-n) ≤ (draws us m).countP q := by
  induction n generalizing m with
  | zero =>
    intro p q hq
    rw [draws, List.countP_singleton]
    by_cases he : p Fin.elim0 = true
    · have hall : ∀ y ∈ draws us m, q y = true := by
        intro y hy
        have h0 : (fun i : Fin 0 => y (Fin.castLE h i)) = Fin.elim0 := by
          funext i
          exact Fin.elim0 i
        apply hq y hy
        rw [h0]
        exact he
      simp only [ite_eq_left he, Nat.one_mul, Nat.sub_zero, List.countP_eq_length.mpr hall,
        draws_length, Nat.le_refl]
    · simp [he]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro p q hq
      rw [draws, draws, Nat.succ_sub_succ]
      apply count_rows
      intro u hu
      rw [List.countP_map, List.countP_map]
      have h' := Nat.le_of_succ_le_succ h
      apply ih h'
      intro y hy hp
      have hy' : prepend u y ∈ draws us (m+1) := by
        rw [draws, List.mem_flatMap]
        exact ⟨u, hu, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
      apply hq (prepend u y) hy'
      have he : (fun i : Fin (n+1) => prepend u y (Fin.castLE h i)) =
          prepend u (fun i : Fin n => y (Fin.castLE h' i)) := by
        funext i
        cases i using Fin.cases <;> simp [prepend]
      rw [he]
      exact hp

/-- A bound on the exceptional fraction persists for prefixes if we only
ask that a prefix admit at least one good completion. -/
theorem prefix_exceptions {D : Type} (us : List D) {n m t : Nat} (h : n ≤ m)
    (hp : 0 < us.length) (bad : (Fin m → D) → Bool)
    (hc : t * (draws us m).countP bad ≤ (draws us m).length) :
    ∃ E : List (Fin n → D), t * E.length ≤ us.length ^ n ∧
      ∀ ω ∈ draws us n, ω ∉ E → ∃ v ∈ draws us m, bad v = false ∧
        ∀ i : Fin n, v (Fin.castLE h i) = ω i := by
  classical
  let good (ω : Fin n → D) := ∃ v ∈ draws us m, bad v = false ∧
    ∀ i : Fin n, v (Fin.castLE h i) = ω i
  let p (ω : Fin n → D) := decide (¬ good ω)
  refine ⟨(draws us n).filter p, ?_, ?_⟩
  · have hcount := count_extensions us h p bad (by
      intro v hv hit
      have hn : ¬ good (fun i => v (Fin.castLE h i)) := of_decide_eq_true hit
      cases hb : bad v with
      | true => rfl
      | false => exact (hn ⟨v, hv, hb, fun _ => rfl⟩).elim)
    rw [← List.countP_eq_length_filter]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m-n) hp)
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le h]
    rw [draws_length] at hc
    exact Nat.le_trans (Nat.mul_le_mul_left _ hcount) hc
  · intro ω hω hE
    change good ω
    apply Classical.byContradiction
    intro hn
    exact hE (List.mem_filter.mpr ⟨hω, decide_eq_true hn⟩)

end Plank
