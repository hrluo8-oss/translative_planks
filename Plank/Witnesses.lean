module
public import Std

/-!
# Enumerating the finite witnesses

A witness records the sampled planks (index, narrow/wide tag and grid offset)
and the list of indices which pass the resulting test. The latter must be a
sublist of the full list and disjoint from the code. No offsets are recorded
for tested indices.

We may overcount by allowing repeated entries in a code. A sample has at most
one entry per ten tested indices. For each fixed test length, the bound uses
Pascal's recursion to count test sets and one extra symbol per sample slot for
padding. All counts include multiplicities in the input lists.
-/

@[expose] public section

namespace Plank

abbrev Witness (α : Type u) (G : Type v) := List (α × Bool × G) × List α

variable {α : Type u} {G : Type v}

/-- The binomial coefficient, defined by Pascal's recursion. -/
def chooseCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseCount n (k + 1) + chooseCount n k

/-- All sublists of exactly the specified length. -/
def testSublists : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | i :: xs, k + 1 =>
    testSublists xs (k + 1) ++ (testSublists xs k).map (i :: ·)

theorem testSublists_length (full : List α) (k : Nat) :
    (testSublists full k).length = chooseCount full.length k := by
  induction full generalizing k with
  | nil => cases k <;> rfl
  | cons i xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [testSublists, List.length_append, List.length_map, ih, ih,
        List.length_cons, chooseCount]

theorem mem_testSublists {full U : List α} {k : Nat} :
    U ∈ testSublists full k ↔ U.Sublist full ∧ U.length = k := by
  induction full generalizing k U with
  | nil =>
    cases k <;> cases U <;> simp [testSublists]
  | cons i xs ih =>
    cases k with
    | zero => cases U <;> simp [testSublists]
    | succ k =>
      rw [testSublists, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨h, he⟩ | ⟨ys, h, rfl⟩)
        · exact ⟨.inl h, he⟩
        · obtain ⟨hs, he⟩ := ih.mp h
          exact ⟨.inr ⟨ys, rfl, hs⟩, by rw [List.length_cons, he]⟩
      · rintro ⟨h | ⟨ys, rfl, hs⟩, he⟩
        · exact .inl ⟨h, he⟩
        · exact .inr ⟨ys, ih.mpr ⟨hs, Nat.succ.inj he⟩, rfl⟩

private theorem flat_length {A : Type u} {B : Type v}
    (xs : List A) (f : A → List B) (m : Nat) (h : ∀ x, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  rw [List.length_flatMap]
  simp only [h, List.map_const', List.sum_replicate_nat]

/-- Words over the given alphabet of any length from zero through k. -/
def shortWords (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: alphabet.flatMap fun i => (shortWords alphabet k).map (i :: ·)

theorem mem_shortWords {alphabet code : List α} {k : Nat} :
    code ∈ shortWords alphabet k ↔ code.length ≤ k ∧ ∀ j ∈ code, j ∈ alphabet := by
  induction k generalizing code with
  | zero => cases code <;> simp [shortWords]
  | succ k ih =>
    cases code with
    | nil => simp [shortWords]
    | cons i xs =>
      rw [shortWords, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (he | ⟨j, hj, h⟩)
        · cases he
        obtain ⟨ys, hys, heq⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨hlen, hall⟩ := ih.mp hys
        exact ⟨Nat.succ_le_succ hlen, fun a ha => (List.mem_cons.mp ha).elim
          (fun e => e.symm ▸ hj) (hall a)⟩
      · rintro ⟨hlen, hall⟩
        exact .inr ⟨i, hall i List.mem_cons_self, List.mem_map.mpr
          ⟨xs, ih.mpr ⟨Nat.le_of_succ_le_succ hlen,
            fun a ha => hall a (List.mem_cons_of_mem i ha)⟩, rfl⟩⟩

/-- Padding yields an elementary upper bound valid even for an empty alphabet. -/
theorem shortWords_length_le (alphabet : List α) (k : Nat) :
    (shortWords alphabet k).length ≤ (1 + alphabet.length)^k := by
  induction k with
  | zero => simp [shortWords]
  | succ k ih =>
    rw [shortWords, List.length_cons, flat_length _ _ (shortWords alphabet k).length
      (fun i => List.length_map _)]
    have h₁ := Nat.mul_le_mul_left alphabet.length ih
    have h₂ := Nat.one_le_pow k (1 + alphabet.length) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm _ (1 + alphabet.length), Nat.add_mul, Nat.one_mul]
    omega

/-- Each recorded plank has an index, a choice of two types and an offset. -/
def codeAlphabet (full : List α) (grid : List G) : List (α × Bool × G) :=
  full.flatMap fun i =>
    grid.map (fun g => (i, true, g)) ++ grid.map (fun g => (i, false, g))

theorem codeAlphabet_length (full : List α) (grid : List G) :
    (codeAlphabet full grid).length = 2 * full.length * grid.length := by
  unfold codeAlphabet
  rw [flat_length _ _ (grid.length + grid.length) (fun i => by simp)]
  rw [Nat.mul_add, Nat.two_mul, Nat.add_mul]

theorem mem_codeAlphabet {full : List α} {grid : List G} {s : α × Bool × G} :
    s ∈ codeAlphabet full grid ↔ s.1 ∈ full ∧ s.2.2 ∈ grid := by
  obtain ⟨i,b,g⟩ := s
  cases b <;> simp [codeAlphabet]

variable [DecidableEq α]

/-- All codes of the permitted lengths whose indices avoid U. -/
def codes (full : List α) (grid : List G) (U : List α) : List (List (α × Bool × G)) :=
  (shortWords (codeAlphabet full grid) (U.length / 10)).filter
    (fun code => code.all (fun s => decide (s.1 ∉ U)))

theorem mem_codes {full U : List α} {grid : List G} {code : List (α × Bool × G)} :
    code ∈ codes full grid U ↔
      10 * code.length ≤ U.length ∧
        ∀ s ∈ code, s.1 ∈ full ∧ s.2.2 ∈ grid ∧ s.1 ∉ U := by
  simp only [codes, List.mem_filter, mem_shortWords, mem_codeAlphabet,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hmem⟩, hdisj⟩
    exact ⟨by omega, fun s hs => ⟨(hmem s hs).1, (hmem s hs).2, hdisj s hs⟩⟩
  · rintro ⟨hlen, h⟩
    exact ⟨⟨by omega, fun s hs => ⟨(h s hs).1, (h s hs).2.1⟩⟩, fun s hs => (h s hs).2.2⟩

theorem codes_length_le (full : List α) (grid : List G) (U : List α) :
    (codes full grid U).length ≤ (1 + 2 * full.length * grid.length) ^ (U.length / 10) := by
  unfold codes
  rw [← codeAlphabet_length full grid]
  exact Nat.le_trans (List.length_filter_le _ _) (shortWords_length_le _ _)

/-- Enumerate by number of tested indices, without choosing their offsets. -/
def witnessesAt (full : List α) (grid : List G) (ℓ : Nat) : List (Witness α G) :=
  (testSublists full ℓ).flatMap fun U =>
    (codes full grid U).map (fun code => (code, U))

theorem mem_witnessesAt {full U : List α} {grid : List G}
    {code : List (α × Bool × G)} {ℓ : Nat} :
    (code, U) ∈ witnessesAt full grid ℓ ↔
      U.Sublist full ∧ U.length = ℓ ∧ code ∈ codes full grid U := by
  rw [witnessesAt, List.mem_flatMap]
  constructor
  · rintro ⟨V, hv, h⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(mem_testSublists.mp hv).1, (mem_testSublists.mp hv).2, hc⟩
  · rintro ⟨hs, hl, hc⟩
    exact ⟨U, mem_testSublists.mpr ⟨hs, hl⟩, List.mem_map.mpr ⟨code, hc, rfl⟩⟩

/-- Test lengths in the interval [minTests,n], empty if n is too small. -/
def testLengths (n minTests : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun ℓ => decide (minTests ≤ ℓ))

theorem mem_testLengths {n minTests ℓ : Nat} :
    ℓ ∈ testLengths n minTests ↔ minTests ≤ ℓ ∧ ℓ ≤ n := by
  simp only [testLengths, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- All admissible witnesses. Code letters can repeat, increasing the count
but preserving disjointness from the tested indices. -/
def witnesses (full : List α) (grid : List G) (minTests : Nat) : List (Witness α G) :=
  (testLengths full.length minTests).flatMap (witnessesAt full grid)

theorem mem_witnesses {full U : List α} {grid : List G}
    {code : List (α × Bool × G)} {minTests : Nat} :
    (code, U) ∈ witnesses full grid minTests ↔
      U.Sublist full ∧ minTests ≤ U.length ∧ 10 * code.length ≤ U.length ∧
        ∀ s ∈ code, s.1 ∈ full ∧ s.2.2 ∈ grid ∧ s.1 ∉ U := by
  simp only [witnesses, List.mem_flatMap, mem_testLengths, mem_witnessesAt, mem_codes]
  constructor
  · rintro ⟨ℓ, ⟨hmin, _⟩, hs, rfl, conditions⟩
    exact ⟨hs, hmin, conditions⟩
  · rintro ⟨hs, hmin, conditions⟩
    exact ⟨U.length, ⟨hmin, hs.length_le⟩, hs, rfl, conditions⟩

private theorem flat_length_le {A : Type u} {B : Type v}
    (xs : List A) (g : A → List B) (m : Nat) (h : ∀ x ∈ xs, (g x).length ≤ m) :
    (xs.flatMap g).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ m]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- Count the test sets of size ℓ, then bound the number of codes for each. -/
theorem witnessesAt_length_le (full : List α) (grid : List G) (ℓ : Nat) :
    (witnessesAt full grid ℓ).length ≤
      chooseCount full.length ℓ * (1 + 2 * full.length * grid.length) ^ (ℓ / 10) := by
  rw [witnessesAt, ← testSublists_length full ℓ]
  apply flat_length_le
  intro U hU
  rw [List.length_map]
  have h := codes_length_le full grid U
  rw [(mem_testSublists.mp hU).2] at h
  exact h

private theorem witnessesAt_sum_le (full : List α) (grid : List G) (ℓ : Nat) (f : Nat → Nat) :
    ((witnessesAt full grid ℓ).map fun w => f w.2.length).sum ≤
      chooseCount full.length ℓ * (1 + 2 * full.length * grid.length) ^ (ℓ / 10) * f ℓ := by
  have heq : (witnessesAt full grid ℓ).map (fun w => f w.2.length) =
      (witnessesAt full grid ℓ).map (fun _ => f ℓ) := by
    apply List.map_congr_left
    rintro ⟨code,U⟩ hw
    exact congrArg f (mem_witnessesAt.mp hw).2.1
  rw [heq, List.map_const', List.sum_replicate_nat]
  exact Nat.mul_le_mul_right _ (witnessesAt_length_le full grid ℓ)

/-- A union bound can charge a different nonnegative integer weight to each test length. -/
theorem witnesses_sum_le (full : List α) (grid : List G) (minTests : Nat) (f : Nat → Nat) :
    ((witnesses full grid minTests).map fun w => f w.2.length).sum ≤
      ((testLengths full.length minTests).map fun ℓ =>
        chooseCount full.length ℓ * (1 + 2 * full.length * grid.length) ^ (ℓ / 10) * f ℓ).sum := by
  unfold witnesses
  generalize testLengths full.length minTests = lengths
  induction lengths with
  | nil => simp
  | cons ℓ ls ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (witnessesAt_sum_le full grid ℓ f) ih

theorem witnesses_length_le (full : List α) (grid : List G) (minTests : Nat) :
    (witnesses full grid minTests).length ≤
      ((testLengths full.length minTests).map fun ℓ =>
        chooseCount full.length ℓ * (1 + 2 * full.length * grid.length) ^ (ℓ / 10)).sum := by
  simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_one] using
    witnesses_sum_le full grid minTests (fun _ => 1)

end Plank
