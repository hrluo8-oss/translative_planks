module
public import Plank.Prefix
import all Plank.Prefix

/-!
# Replacing and shortening product samples

Applying a map to each entry preserves the multiplicity of every raw sample.
The map need not be injective. A short sample is declared exceptional exactly
when all its completions are exceptional.
-/
public section
namespace Plank.Atlas
open Product

theorem draws_map {D A : Type} (us : List D) (f : D → A) (n : Nat) :
    draws (us.map f) n = (draws us n).map (fun x i => f (x i)) := by
  induction n with
  | zero =>
    have he : (fun i : Fin 0 => f (Fin.elim0 i)) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simp only [draws, List.map_cons, List.map_nil, he]
  | succ n ih =>
    rw [draws, draws, List.flatMap_map, List.map_flatMap, ih]
    apply congrArg (fun g : D → List (Fin (n+1) → A) => us.flatMap g)
    funext u
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro x _
    funext i
    cases i using Fin.cases <;> simp [prepend]

/-- Count the same event before or after mapping each independent draw. -/
theorem draws_map_count {D A : Type} (us : List D) (f : D → A) (n : Nat)
    (bad : (Fin n → A) → Bool) :
    (draws (us.map f) n).countP bad =
      (draws us n).countP (fun x => bad (fun i => f (x i))) := by
  rw [draws_map, List.countP_map]
  rfl

/-- A good prefix admits at least one good completion. -/
theorem prefix_count {D : Type} (us : List D) {n m t : Nat} (h : n ≤ m)
    (hp : 0 < us.length) (bad : (Fin m → D) → Bool)
    (hc : t * (draws us m).countP bad ≤ (draws us m).length) :
    ∃ bad' : (Fin n → D) → Bool,
      t * (draws us n).countP bad' ≤ (draws us n).length ∧
      ∀ ω ∈ draws us n, bad' ω = false → ∃ v ∈ draws us m, bad v = false ∧
        ∀ i : Fin n, v (Fin.castLE h i) = ω i := by
  classical
  let good (ω : Fin n → D) := ∃ v ∈ draws us m, bad v = false ∧
    ∀ i : Fin n, v (Fin.castLE h i) = ω i
  let p (ω : Fin n → D) := decide (¬ good ω)
  refine ⟨p, ?_, ?_⟩
  · have hcount := count_extensions us h p bad (by
      intro v hv hit
      have hn : ¬ good (fun i => v (Fin.castLE h i)) := of_decide_eq_true hit
      cases hb : bad v with
      | true => rfl
      | false => exact (hn ⟨v, hv, hb, fun _ => rfl⟩).elim)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m-n) hp)
    rw [draws_length, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le h]
    rw [draws_length] at hc
    exact Nat.le_trans (Nat.mul_le_mul_left _ hcount) hc
  · intro ω _ hgood
    exact Classical.byContradiction (of_decide_eq_false hgood)

end Plank.Atlas
