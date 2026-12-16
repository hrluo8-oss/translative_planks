module

public import Plank.Cloud
public import Plank.Product

/-!
# Independent lattice samples indexed by pairs

Read the coordinates of a product draw in row-major order. Holding all
coordinates but one fixed reduces a bound on the product average to a
bound on a single copy of the lattice cloud.
-/

@[expose] public section
namespace Plank.Atlas
open Plank.Lattice Plank.Product

abbrev Axis (d : Nat) := Fin d × Fin d

def indices (d : Nat) : List (Axis d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map (Prod.mk i)

variable {d : Nat}

@[simp] theorem mem_indices (i : Axis d) : i ∈ indices d :=
  List.mem_flatMap.mpr ⟨i.1, List.mem_finRange _, List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩⟩

@[simp] theorem indices_length (d : Nat) : (indices d).length = d * d := by
  have h (js : List (Fin d)) :
      (js.flatMap fun i => (List.finRange d).map (Prod.mk i)).length = js.length * d := by
    induction js with
    | nil => simp
    | cons i js ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_finRange, ih, List.length_cons, Nat.succ_mul, Nat.add_comm d]
  rw [indices, h, List.length_finRange]

theorem indices_nodup (d : Nat) : (indices d).Nodup := by
  unfold indices List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange d).imp (fun hj he => hj (congrArg Prod.snd he))
  · apply (List.nodup_finRange d).imp
    intro i j hij u hu v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact fun he => hij (congrArg Prod.fst he)

/-- Position of a pair in the enumeration of the axes. -/
def slot (i : Axis d) : Fin (indices d).length :=
  ⟨(indices d).idxOf i, List.idxOf_lt_length_of_mem (mem_indices i)⟩

theorem slot_inj {i j : Axis d} (h : slot i = slot j) : i = j := by
  have he := congrArg (indices d).get h
  simpa only [slot, List.get_eq_getElem, List.getElem_idxOf] using he

/-- All choices of one point for each ordered pair, with multiplicities. -/
def tensor (d : Nat) (xs : List Z) : List (Axis d → Z) :=
  (draws xs (indices d).length).map (fun v i => v (slot i))

@[simp] theorem tensor_length (d : Nat) (xs : List Z) :
    (tensor d xs).length = xs.length ^ (d*d) := by
  simp [tensor]

theorem tensor_nonempty (d : Nat) {xs : List Z} (h : xs ≠ []) : tensor d xs ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [tensor_length]
  exact Nat.pow_pos (List.length_pos_iff.mpr h)

theorem tensor_mem {xs : List Z} {w : Axis d → Z} (hw : w ∈ tensor d xs) (i : Axis d) :
    w i ∈ xs := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact mem_draws.mp hv (slot i)

private theorem sum_perm {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_fibers {X Y : Type} (ws : List X) (fib : X → List Y) (f : Y → Rat)
    (C : Rat) (h : ∀ w, ((fib w).map f).sum ≤ (fib w).length * C) :
    ((ws.flatMap fib).map f).sum ≤ (ws.flatMap fib).length * C := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
      Rat.natCast_add, Rat.add_mul]
    grind

/-- A uniform one-coordinate average bound implies the same bound over all draws. -/
theorem tensor_bound (xs : List Z) (i : Axis d) (f : (Axis d → Z) → Rat) (C : Rat)
    (h : ∀ w : Axis d → Z,
      (xs.map (fun x => f (fun j => if j = i then x else w j))).sum ≤ xs.length * C) :
    ((tensor d xs).map f).sum ≤ (tensor d xs).length * C := by
  obtain ⟨bases, hp⟩ := coordinate_fibers xs (slot i)
  let read (v : Fin (indices d).length → Z) (j : Axis d) := v (slot j)
  change (((draws xs (indices d).length).map read).map f).sum ≤
    ((draws xs (indices d).length).map read).length * C
  rw [List.map_map, List.length_map, sum_perm (hp.map (f ∘ read)), hp.length_eq]
  apply sum_fibers
  intro w
  have he (x : Z) : read (update w (slot i) x) = fun j => if j = i then x else read w j := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [read]
    · rw [ite_eq_right hj]
      exact update_other _ _ _ (fun h' => hj (slot_inj h'))
  simpa only [List.map_map, Function.comp_def, List.length_map, he] using h (read w)

end Plank.Atlas
