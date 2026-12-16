module
public import Plank.Sampling
public import Plank.GoodSample
public import Plank.UnionBound

/-!
# Recording only the sampled planks

A slot stores one sampled index, one bit indicating a narrow or wide plank,
and the grid offset of that plank. The test function can be reconstructed
from these slots and the sampled directions. In particular, the deletion
set S and the offsets of the tested indices do not occur in the code.
-/

@[expose] public section

namespace Plank.Encoding

open Plank.Sampling

variable {α : Type u} {G : Type v} {X : Type w} {Ω : Type z}

/-- Only the labels and incidences at sampled indices can affect the test. -/
theorem sampleH_congr (m : Nat) {A : List α}
    {narrow narrow' hit hit' wide wide' : α → Bool}
    (hn : ∀ i ∈ A, narrow i = narrow' i)
    (hh : ∀ i ∈ A, hit i = hit' i)
    (hw : ∀ i ∈ A, wide i = wide' i) :
    sampleH m narrow hit wide A = sampleH m narrow' hit' wide' A := by
  have ht : A.countP (fun i => hit i && narrow i) =
      A.countP (fun i => hit' i && narrow' i) :=
    List.countP_congr (fun i hi => by rw [hh i hi, hn i hi])
  have hb : A.countP (fun i => wide i && !(narrow i)) =
      A.countP (fun i => wide' i && !(narrow' i)) :=
    List.countP_congr (fun i hi => by rw [hw i hi, hn i hi])
  simp only [sampleH, H, test, List.countP_filter, ht, hb]

/-- For a fixed tested index, the only further input is its own signed
weight d on the points. Data at all other unsampled indices may vary. -/
theorem Y_congr (m : Nat) {points : List X} {A : List α}
    {d d' : X → Rat} {narrow narrow' : α → Bool} {hit hit' wide wide' : X → α → Bool}
    (hd : ∀ x ∈ points, d x = d' x)
    (hn : ∀ i ∈ A, narrow i = narrow' i)
    (hh : ∀ x ∈ points, ∀ i ∈ A, hit x i = hit' x i)
    (hw : ∀ x ∈ points, ∀ i ∈ A, wide x i = wide' x i) :
    Y m points d narrow hit wide A = Y m points d' narrow' hit' wide' A := by
  unfold Y weighted
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  dsimp only
  rw [hd x hx, sampleH_congr m hn (hh x hx) (hw x hx)]

/-- One entry for each sampled index, in the original order. -/
def encode (narrow : α → Bool) (offset : α → G) (A : List α) : List (α × Bool × G) :=
  A.map fun i => (i, narrow i, offset i)

theorem encode_indices (narrow : α → Bool) (offset : α → G) (A : List α) :
    (encode narrow offset A).map Prod.fst = A := by
  rw [encode, List.map_map]
  exact List.map_id _

theorem encode_length (narrow : α → Bool) (offset : α → G) (A : List α) :
    (encode narrow offset A).length = A.length := List.length_map _

/-- Evaluate the normalized test directly on an annotated sample. -/
def readH (m : Nat) (hit wide : X → α → G → Bool)
    (code : List (α × Bool × G)) (x : X) : Rat :=
  sampleH m (fun s => s.2.1) (fun s => hit x s.1 s.2.2)
    (fun s => wide x s.1 s.2.2) code

theorem readH_bound (m : Nat) (hit wide : X → α → G → Bool)
    (code : List (α × Bool × G)) (x : X) :
    (readH m hit wide code x).abs ≤ 1 := by
  unfold readH sampleH
  exact H_bound _ _ _ _ _

theorem readH_encode (m : Nat) (hit wide : X → α → G → Bool)
    (narrow : α → Bool) (offset : α → G) (A : List α) (x : X) :
    readH m hit wide (encode narrow offset A) x =
      sampleH m narrow (fun i => hit x i (offset i)) (fun i => wide x i (offset i)) A := by
  simp only [readH, sampleH, H, test, encode, List.countP_filter,
    List.countP_map, Function.comp_def]

/-- Once the sampled plank data are fixed, the score is obtained by pairing
the decoded function with the tested index's weight. -/
theorem weighted_readH_encode (m : Nat) (points : List X) (d : X → Rat)
    (hit wide : X → α → G → Bool) (narrow : α → Bool) (offset : α → G) (A : List α) :
    weighted points d (readH m hit wide (encode narrow offset A)) =
      Y m points d narrow (fun x i => hit x i (offset i))
        (fun x i => wide x i (offset i)) A := by
  unfold Y
  exact congrArg (weighted points d) (funext (readH_encode m hit wide narrow offset A))

/-- A fixed code tests index i by allowing it any offset in the grid. -/
def testAt (m : Nat) (points : List X) (grid : List G) (a : Rat)
    (hit wide : Ω → X → α → G → Bool) (d : Ω → α → G → X → Rat)
    (code : List (α × Bool × G)) (i : α) (ω : Ω) : Bool :=
  grid.any fun g => decide (a ≤ weighted points (d ω i g) (readH m (hit ω) (wide ω) code))

/-- The list of tests for one code and one list of tested indices. -/
def tests (m : Nat) (points : List X) (grid : List G) (a : Rat)
    (hit wide : Ω → X → α → G → Bool) (d : Ω → α → G → X → Rat)
    (code : List (α × Bool × G)) (U : List α) : List (Ω → Bool) :=
  U.map (testAt m points grid a hit wide d code)

theorem tests_length (m : Nat) (points : List X) (grid : List G) (a : Rat)
    (hit wide : Ω → X → α → G → Bool) (d : Ω → α → G → X → Rat)
    (code : List (α × Bool × G)) (U : List α) :
    (tests m points grid a hit wide d code U).length = U.length := List.length_map _

section Witness

variable {m : Nat} {points : List X} {grid : List G} {a : Rat}
  {hit wide : Ω → X → α → G → Bool} {d : Ω → α → G → X → Rat}
  {code : List (α × Bool × G)} {U A : List α} {i : α} {ω ω' : Ω}

theorem testAt_iff :
    testAt m points grid a hit wide d code i ω = true ↔
      ∃ g ∈ grid, a ≤ weighted points (d ω i g) (readH m (hit ω) (wide ω) code) := by
  simp only [testAt, List.any_eq_true, decide_eq_true_eq]

/-- Changing the draw has no effect if the sampled incidences and the
tested index's own weights on the grid stay fixed. -/
theorem testAt_congr
    (hh : ∀ x ∈ points, ∀ s ∈ code, hit ω x s.1 s.2.2 = hit ω' x s.1 s.2.2)
    (hw : ∀ x ∈ points, ∀ s ∈ code, wide ω x s.1 s.2.2 = wide ω' x s.1 s.2.2)
    (hd : ∀ g ∈ grid, ∀ x ∈ points, d ω i g x = d ω' i g x) :
    testAt m points grid a hit wide d code i ω = testAt m points grid a hit wide d code i ω' := by
  have he (g : G) (hg : g ∈ grid) :
      weighted points (d ω i g) (readH m (hit ω) (wide ω) code) =
      weighted points (d ω' i g) (readH m (hit ω') (wide ω') code) := by
    unfold weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [hd g hg x hx]
    exact congrArg (fun b => d ω' i g x * b)
      (sampleH_congr m (fun s _ => (rfl : s.2.1 = s.2.1)) (hh x hx) (hw x hx))
  rw [Bool.eq_iff_iff, testAt_iff, testAt_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rw [← he g hg]; exact h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rw [he g hg]; exact h⟩

theorem passes_iff :
    UnionBound.passes (tests m points grid a hit wide d code U) ω = true ↔
      ∀ i ∈ U, ∃ g ∈ grid,
        a ≤ weighted points (d ω i g) (readH m (hit ω) (wide ω) code) := by
  simp only [UnionBound.passes, tests, List.all_map, List.all_eq_true,
    Function.comp_def, testAt_iff]

/-- The actual offsets on U certify the existence of successful grid choices.
No offset on U needs to be included in the code. -/
theorem passes_of_Y (hit wide : Ω → X → α → G → Bool) (d : Ω → α → G → X → Rat)
    (ω : Ω) (narrow : α → Bool) (offset : α → G)
    (hoff : ∀ i ∈ U, offset i ∈ grid)
    (hy : ∀ i ∈ U, a ≤ Y m points (d ω i (offset i)) narrow
      (fun x j => hit ω x j (offset j)) (fun x j => wide ω x j (offset j)) A) :
    UnionBound.passes (tests m points grid a hit wide d (encode narrow offset A) U) ω =
      true := by
  apply passes_iff.mpr
  intro i hi
  refine ⟨offset i, hoff i hi, ?_⟩
  rw [weighted_readH_encode]
  exact hy i hi

/-- A successful sample gives a short, disjoint description of the common
test. The descriptor uses no information about the labels outside A. -/
theorem exists_code (hit wide : Ω → X → α → G → Bool) (d : Ω → α → G → X → Rat)
    (ω : Ω) (narrow : α → Bool) (offset : α → G)
    {full S : List α} {bad : List α → α → Bool}
    (hs : S.Sublist full) (good : GoodSample.Good full S bad A U)
    (hoff : ∀ i ∈ full, offset i ∈ grid)
    (hy : ∀ i ∈ U, a ≤ Y m points (d ω i (offset i)) narrow
      (fun x j => hit ω x j (offset j)) (fun x j => wide ω x j (offset j)) A) :
    ∃ c : List (α × Bool × G), c.map Prod.fst = A ∧
      (∀ s ∈ c, s.2.2 ∈ grid) ∧ (∀ i ∈ U, i ∉ c.map Prod.fst) ∧
      10 * c.length ≤ U.length ∧
      UnionBound.passes (tests m points grid a hit wide d c U) ω = true := by
  refine ⟨encode narrow offset A, encode_indices _ _ _, ?_, ?_, ?_, ?_⟩
  · intro s h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hoff i (good.sample.subset hi)
  · rw [encode_indices]
    exact good.disjoint
  · rw [encode_length]
    exact good.small
  · exact passes_of_Y hit wide d ω narrow offset
      (fun i hi => hoff i (hs.subset (good.tested.subset hi))) hy

end Witness

end Plank.Encoding
