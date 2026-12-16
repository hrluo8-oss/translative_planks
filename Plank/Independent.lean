module
public import Plank.Encoding
public import Plank.Product
public import Plank.SingleTest

/-!
# The tests for one fixed description

Changing the direction at an unsampled index leaves the reconstructed
function unchanged. Hence the test for this index sees a fixed function
on its fiber, and the tests at the other unsampled indices stay fixed.
-/

public section

namespace Plank.Independent

open Plank.Encoding Plank.Sampling

variable {X : Type u} {D : Type v} {G : Type w}
  {points : List X} {us : List D} {grid : List G} {d : D → G → X → Rat}
  {n A B : Nat} {a : Rat} {U : List (Fin n)} {code : List (Fin n × Bool × G)}

/-- The value read from the code is unchanged when a coordinate outside the
sample is resampled. -/
theorem readH_update (m : Nat) (hit wide : D → G → X → Bool)
    {i : Fin n} (hi : i ∉ code.map Prod.fst) (ω : Fin n → D) (u : D) :
    readH m (fun x j g => hit (Product.update ω i u j) g x)
      (fun x j g => wide (Product.update ω i u j) g x) code =
    readH m (fun x j g => hit (ω j) g x) (fun x j g => wide (ω j) g x) code := by
  have he (s : Fin n × Bool × G) (hs : s ∈ code) :
      Product.update ω i u s.1 = ω s.1 := by
    apply Product.update_other
    intro h
    exact hi (h ▸ (List.mem_map_of_mem (f := Prod.fst) hs))
  funext x
  unfold readH
  apply sampleH_congr
  · exact fun _ _ => rfl
  · intro s hs
    simp only [he s hs]
  · intro s hs
    simp only [he s hs]

/-- Apply the one-direction estimate on each fiber. The fixed code can be
arbitrary, provided its sampled indices are disjoint from the tested list. -/
theorem fiber_bound (m : Nat) (hit wide : D → G → X → Bool)
    (geom : SingleTest.Geometry points us grid d a A B)
    (hn : U.Nodup) (hdis : ∀ i ∈ U, i ∉ code.map Prod.fst) :
    UnionBound.FiberBound (Product.draws us n) A B
      (tests m points grid a (fun ω x i g => hit (ω i) g x)
        (fun ω x i g => wide (ω i) g x) (fun ω i g => d (ω i) g) code U) := by
  unfold tests
  apply Product.fiber_bound us hn
  · intro i hi ω
    simp only [testAt, Product.update_self, readH_update m hit wide (hdis i hi)]
    exact SingleTest.count_bound geom _ (readH_bound _ _ _ _)
  · intro i hi j _ hji ω u
    simp only [testAt, Product.update_other ω i u hji, readH_update m hit wide (hdis i hi)]

end Plank.Independent
