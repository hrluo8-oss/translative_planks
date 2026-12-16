module

public import Plank.Comparison
public import Plank.Independent
public import Plank.Witnesses

/-!
# A finite criterion for a family with no covering placement

For each outcome the adversary sees the whole tuple of directions before
assigning the offsets. A cover would produce one of the enumerated witnesses.
The product bound for a fixed witness is unconditional, even though the
method of finding a witness only works outside the exceptional set.
-/
@[expose] public section
namespace Plank

open UnionBound Replacement
variable {X : Type u} {Dir : Type v} {G : Type w} {n : Nat}

abbrev testsFor (P : Params) (points : List X) (grid : List G)
    (hit wide : Dir → G → X → Bool) (w : Witness (Fin n) G) :
    List ((Fin n → Dir) → Bool) :=
  Encoding.tests (28*P.k) points grid P.a (fun ω x i g => hit (ω i) g x)
    (fun ω x i g => wide (ω i) g x)
    (fun ω i g x => I (hit (ω i) g x) - P.β * I (wide (ω i) g x)) w.1 w.2

variable {P : Params} {points : List X} {us : List Dir} {grid : List G}
    {hit wide : Dir → G → X → Bool} {A B : Nat}

theorem witness_of_cover (hp : P.ValidAt n points.length) (ω : Fin n → Dir)
    (j : Fin n → G) (hj : ∀ i, j i ∈ grid)
    (hc : Control P points (List.finRange n)
      (fun x i => hit (ω i) (j i) x) (fun x i => wide (ω i) (j i) x))
    (hcov : ∀ x ∈ points, ∃ i, hit (ω i) (j i) x = true) :
    ∃ w ∈ witnesses (List.finRange n) grid P.minTests, passes (testsFor P points grid hit wide w) ω = true := by
  have hn := List.nodup_finRange n
  obtain ⟨S,T,U,hs,good,hy,hlen⟩ := cover_forces_sample hn
    (by simpa only [List.length_finRange] using hp) hc
    (fun x hx => by obtain ⟨i,hi⟩ := hcov x hx; exact ⟨i,List.mem_finRange _,hi⟩)
  obtain ⟨c,he,hg,hd,hcsize,hpass⟩ := Encoding.exists_code (m := 28*P.k)
    (points := points) (grid := grid) (a := P.a)
    (fun (v : Fin n → Dir) x i g => hit (v i) g x)
    (fun v x i g => wide (v i) g x)
    (fun v i g x => I (hit (v i) g x) - P.β * I (wide (v i) g x))
    ω (fun i => decide (i ∈ S)) j hs good (fun i _ => hj i) hy
  refine ⟨(c,U), mem_witnesses.mpr ⟨good.tested.trans hs,hlen,hcsize,?_⟩,hpass⟩
  intro s h
  exact ⟨List.mem_finRange _, hg s h, fun hu => hd _ hu (List.mem_map.mpr ⟨s,h,rfl⟩)⟩

/-- Integer costs with denominator B^n. The code length is at most ℓ/10. -/
def witnessCost (n gridSize minTests A B : Nat) : Nat :=
  ((testLengths n minTests).map fun ℓ =>
    chooseCount n ℓ * (1 + 2*n*gridSize)^(ℓ/10) * cost A B n ℓ).sum

private theorem actual_cost_le (P : Params) (points : List X) (grid : List G)
    (hit wide : Dir → G → X → Bool) (n A B : Nat) :
    totalCost (witnesses (List.finRange n) grid P.minTests)
      (testsFor P points grid hit wide) A B n ≤ witnessCost n grid.length P.minTests A B := by
  unfold totalCost witnessCost
  simp only [testsFor, Encoding.tests_length]
  simpa only [List.length_finRange] using
    witnesses_sum_le (List.finRange n) grid P.minTests (cost A B n)

private theorem budget_arithmetic {b w t d e : Nat} (hd : 0 < d) (he : 2*e ≤ d)
    (hw : t ≤ w) (h : 2*w < b) : b*e + t*d < b*d := by
  have h₁ := Nat.mul_le_mul_left b he
  have h₂ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hw) h) hd
  rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at h₂
  omega

/-- A single tuple works for every placement on the grid. -/
theorem finite_obstruction (hp : P.ValidAt n points.length) (hne : us ≠ [])
    (geom : SingleTest.Geometry points us grid
      (fun u g x => I (hit u g x) - P.β * I (wide u g x)) P.a A B)
    (bad : (Fin n → Dir) → Bool)
    (hbad : 2*(Product.draws us n).countP bad ≤ (Product.draws us n).length)
    (ctrl : ∀ ω ∈ Product.draws us n, bad ω = false → ∀ j : Fin n → G, (∀ i, j i ∈ grid) →
      Control P points (List.finRange n) (fun x i => hit (ω i) (j i) x)
        (fun x i => wide (ω i) (j i) x))
    (hcost : 2 * witnessCost n grid.length P.minTests A B < B^n) :
    ∃ ω : Fin n → Dir, (∀ i, ω i ∈ us) ∧
      ∀ j : Fin n → G, (∀ i, j i ∈ grid) → ∃ x ∈ points, ∀ i, hit (ω i) (j i) x = false := by
  let fails := fun (ω : Fin n → Dir) (j : Fin n → G) =>
    (∀ i, j i ∈ grid) ∧ (∀ x ∈ points, ∃ i, hit (ω i) (j i) x = true)
  let ws := witnesses (List.finRange n) grid P.minTests
  let tests := testsFor (n := n) P points grid hit wide
  have bound (w : Witness (Fin n) G) (hw : w ∈ ws) :
      (tests w).length ≤ n ∧ FiberBound (Product.draws us n) A B (tests w) := by
    obtain ⟨c,U⟩ := w
    obtain ⟨hs,_,_,hc⟩ := mem_witnesses.mp hw
    have hd : ∀ i ∈ U, i ∉ c.map Prod.fst := by
      intro i hi hi'
      obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hi'
      exact (hc s hs').2.2 hi
    have hb := Independent.fiber_bound (U := U) (code := c) (28*P.k) hit wide geom
      (hs.nodup (List.nodup_finRange n)) hd
    dsimp only [tests, testsFor]
    constructor
    · rw [Encoding.tests_length]
      simpa only [List.length_finRange] using hs.length_le
    · exact hb
  have pos : 0 < (Product.draws us n).length := by
    rw [Product.draws_length]
    exact Nat.pow_pos (show 0 < us.length by cases us <;> simp_all)
  obtain ⟨ω,hω,_,hall⟩ := exists_uniformly_good (fails := fails) (pairBad := bad)
    (tests := tests) (ws := ws) (a := A) (b := B) (m := n) (draws := Product.draws us n)
    (fun ω hω hb j h => witness_of_cover (hit := hit) (wide := wide) (points := points) (grid := grid) hp ω j h.1 (ctrl ω hω hb j h.1) h.2)
    bound (budget_arithmetic pos hbad (actual_cost_le P points grid hit wide n A B) hcost)
  refine ⟨ω,Product.mem_draws.mp hω,?_⟩
  intro j hj
  apply Classical.byContradiction
  intro hh
  apply hall j
  refine ⟨hj,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro h
  exact hh ⟨x,hx,fun i => Bool.eq_false_iff.mpr (fun hi => h ⟨i,hi⟩)⟩

end Plank
