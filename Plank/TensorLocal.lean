module
public import Plank.Tensor
public import Plank.Angles
public import Plank.Masses
public import Plank.AllRows

/-!
# Testing all directions on one product of lattice boxes

Take one copy of the three-dimensional lattice cloud for each ordered
coordinate pair (p,j). Map the copy to the plane spanned by e_p and e_j.
The test point is the sum of these images. For any one or two planks,
freeze every copy except one. This only translates the offsets.
-/
@[expose] public section
namespace Plank.Atlas
open Lattice Scale Replacement
variable {d : Nat}

def projection (u : Fin d → Rat) (w : Axis d → Z) : Rat :=
  ((indices d).map fun i => proj (plane u i.1 i.2) (w i)).sum

def strip (u : Fin d → Rat) (a r : Rat) (w : Axis d → Z) : Bool :=
  decide (a-r ≤ projection u w ∧ projection u w < a+r)

def discrepancy (J : Nat) (u : Fin d → Rat) (a r : Rat) (w : Axis d → Z) : Rat :=
  I (strip u a r w) - 1/(J:Rat) * I (strip u a ((J:Rat)*r) w)

def vary (i : Axis d) (w : Axis d → Z) (x : Z) := fun j => if j = i then x else w j

private theorem linear (i : Axis d) (w : Axis d → Z) (x : Z)
    (f : Axis d → Z → Rat) (xs : List (Axis d)) (hn : xs.Nodup) (hi : i ∈ xs) :
    (xs.map fun j => f j (vary i w x j)).sum =
      (xs.map fun j => f j (w j)).sum - f i (w i) + f i x := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with h|hin
    · subst j
      have e : (xs.map fun j => f j (vary i w x j)) = xs.map (fun j => f j (w j)) := by
        apply List.map_congr_left
        intro j hj
        simp only [vary,ite_eq_right (show j ≠ i from fun he => hne (he ▸ hj))]
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,e]
      simp only [vary]
      grind
    · have hji : j ≠ i := by intro he; subst j; contradiction
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih hn hin]
      simp only [vary,ite_eq_right hji]
      grind

def rest (u : Fin d → Rat) (i : Axis d) (w : Axis d → Z) : Rat :=
  projection u w - proj (plane u i.1 i.2) (w i)

theorem strip_vary (u : Fin d → Rat) (a r : Rat) (i : Axis d) (w : Axis d → Z) (x : Z) :
    strip u a r (vary i w x) = slab (plane u i.1 i.2) (a - rest u i w) r x := by
  have e : projection u (vary i w x) =
      rest u i w + proj (plane u i.1 i.2) x :=
    linear i w x (fun j => proj (plane u j.1 j.2)) _ (indices_nodup d) (mem_indices i)
  apply Bool.eq_iff_iff.mpr
  simp only [strip,slab,decide_eq_true_eq,e]
  grind

theorem discrepancy_vary (J : Nat) (u : Fin d → Rat) (a r : Rat) (i : Axis d)
    (w : Axis d → Z) (x : Z) :
    discrepancy J u a r (vary i w x) =
      value J (plane u i.1 i.2) (a - rest u i w) r x := by
  simp only [discrepancy,value,strip_vary]

theorem fiber {Q : Nat} (c : Cloud Q) (i : Axis d) (f : (Axis d → Z) → Rat)
    (b : Rat) (h : ∀ w, (c.points.map fun x => f (vary i w x)).sum ≤ (Q:Rat)^6 / b) :
    ((tensor d c.points).map f).sum ≤ ((tensor d c.points).length : Rat)/b := by
  have e (t : Rat) : t / b = t * (1 / b) := by rw [Rat.div_def,Rat.div_def,Rat.one_mul]
  rw [e]
  apply tensor_bound c.points i
  intro w
  rw [c.size, ← e]
  exact h w

theorem strip_count (ws : List (Axis d → Z)) (f : (Axis d → Z) → Bool) :
    (ws.map fun w => I (f w)).sum = (ws.countP f : Rat) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
    cases h : f w <;> simp [I,Rat.natCast_add] <;> grind

end Plank.Atlas
