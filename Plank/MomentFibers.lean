module

public import Plank.PairBound
import all Plank.PairBound

/-!
# A weighted row bound

When a weight is independent of the second endpoint of an edge, it stays
constant on each fiber obtained by varying that endpoint. This lets us
average the edge cost even in the presence of the other factors of a moment.
-/

public section
namespace Plank.PairBound
open Plank.Product

private theorem weighted_fibers {X Y : Type} (xs : List X) (fib : X → List Y)
    (f g : Y → Rat) {p : Rat}
    (h : ∀ x ∈ xs, ((fib x).map f).sum ≤ p * ((fib x).map g).sum) :
    ((xs.flatMap fib).map f).sum ≤ p * ((xs.flatMap fib).map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.sum_append, Rat.mul_add]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    grind

private theorem fiber_scale {D : Type} (us : List D) (g : Rat) (f : D → Rat) :
    (us.map (fun u => g * f u)).sum = g * (us.map f).sum := by
  induction us with
  | nil => simp
  | cons u us ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

private theorem fiber_constant {D : Type} (us : List D) (g : Rat) :
    (us.map (fun _ => g)).sum = g * us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add,
      Rat.natCast_ofNat, Rat.mul_add, Rat.mul_one, Rat.add_comm g]

/-- The row mean bounds an edge cost against any nonnegative weight
that stays fixed when resampling its second endpoint. -/
theorem weighted_edge {D : Type} {n : Nat} (us : List D) (cost : D → D → Rat)
    (i j : Fin n) (hne : us ≠ []) (hij : i ≠ j) {p : Rat}
    (hrow : ∀ u ∈ us, (us.map (cost u)).sum ≤ p * us.length)
    (g : (Fin n → D) → Rat) (hg : ∀ x, 0 ≤ g x)
    (hf : ∀ x u, g (update x j u) = g x) :
    ((draws us n).map (fun x => g x * cost (x i) (x j))).sum ≤
      p * ((draws us n).map g).sum := by
  obtain ⟨bases, hp⟩ := coordinate_fibers us j
  rw [sum_perm (hp.map (fun x => g x * cost (x i) (x j))), sum_perm (hp.map g)]
  apply weighted_fibers
  intro x hx
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
  have hmem : update x j v ∈ draws us n := hp.mem_iff.mpr
    (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
  have hi := mem_draws.mp hmem i
  rw [update_other x j v hij] at hi
  simp only [List.map_map, Function.comp_def, hf, update_other _ _ _ hij, update_self]
  rw [fiber_scale us (g x) (cost (x i)), fiber_constant us (g x),
    ← Rat.mul_assoc p, Rat.mul_comm p, Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (hrow _ hi) (hg x)

end Plank.PairBound
