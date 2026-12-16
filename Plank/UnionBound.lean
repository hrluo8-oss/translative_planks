module

public import Std

/-!
# Finite counting for the last union bound

A list of draws gives a finite probability space with multiplicities. A fixed witness
specifies one list of Boolean tests and is bad precisely when all its tests pass.
The only probabilistic input is a **one-test** estimate conditional on the later
tests passing. In particular, no independence between witnesses is needed.

All estimates use counts. With common denominator b^m, a witness with ℓ tests
costs b^(m-ℓ) a^ℓ when the single-test probability bound is a/b.
-/

@[expose] public section

namespace Plank.UnionBound

universe u v
variable {Ω : Type u} {W : Type v}

/-- The event that every test of one fixed witness passes. -/
def passes (ts : List (Ω → Bool)) (x : Ω) : Bool :=
  ts.all (fun t => t x)

/-- A one-step conditional count bound, testing from right to left.
It also makes sense when the conditioning event is empty. -/
def ConditionalBound (draws : List Ω) (a b : Nat) : List (Ω → Bool) → Prop
  | [] => True
  | t :: ts =>
    b * draws.countP (passes (t :: ts)) ≤ a * draws.countP (passes ts) ∧
      ConditionalBound draws a b ts

/-- A sufficient condition for one-step bounds. For each fresh test we can
partition the sample space into fibers. The later tests' joint result stays
fixed along each fiber, while at most an a/b fraction of the fiber passes the
fresh test. The partition may change with the test. For a finite product space,
freeze all coordinates except the fresh one. -/
def FiberBound (draws : List Ω) (a b : Nat) : List (Ω → Bool) → Prop
  | [] => True
  | t :: ts =>
    (∃ fibers : List (List Ω), draws.Perm fibers.flatten ∧
      ∀ f ∈ fibers, b * f.countP t ≤ a * f.length ∧
        ∃ c : Bool, ∀ x ∈ f, passes ts x = c) ∧
    FiberBound draws a b ts

/-- On a fiber either all the later tests pass everywhere or no draw passes
all of them. Summing the resulting one-step inequalities gives the conditional
estimate without dividing by the size of the conditioning event. -/
theorem conditional_of_fibers {draws : List Ω} {a b : Nat} {ts : List (Ω → Bool)}
    (h : FiberBound draws a b ts) : ConditionalBound draws a b ts := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih =>
    obtain ⟨⟨fibers, hperm, hf⟩, hrest⟩ := h
    refine ⟨?_, ih hrest⟩
    rw [hperm.countP_eq (passes (t :: ts)), hperm.countP_eq (passes ts)]
    clear hperm
    induction fibers with
    | nil => simp
    | cons f fs ihf =>
      have one : b * f.countP (passes (t :: ts)) ≤ a * f.countP (passes ts) := by
        obtain ⟨hsize, c, hc⟩ := hf f (by simp)
        cases c with
        | false =>
          have empty : f.countP (passes (t :: ts)) = 0 := by
            apply List.countP_eq_zero.mpr
            intro x hx
            change ¬ (t x && passes ts x) = true
            simp [hc x hx]
          rw [empty, Nat.mul_zero]
          exact Nat.zero_le _
        | true =>
          have same : f.countP (passes (t :: ts)) = f.countP t := by
            apply List.countP_congr
            intro x hx
            change ((t x && passes ts x) = true ↔ t x = true)
            simp [hc x hx]
          rw [same, List.countP_eq_length.mpr hc]
          exact hsize
      rw [List.flatten_cons, List.countP_append, List.countP_append, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add one (ihf (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- The product estimate for one witness. -/
theorem product_bound {draws : List Ω} {a b : Nat} {ts : List (Ω → Bool)}
    (h : ConditionalBound draws a b ts) :
    b ^ ts.length * draws.countP (passes ts) ≤ a ^ ts.length * draws.length := by
  induction ts with
  | nil =>
    unfold passes
    simp
  | cons t ts ih =>
    obtain ⟨hstep, hrest⟩ := h
    rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    calc
      _ ≤ b ^ ts.length * (a * draws.countP (passes ts)) :=
        Nat.mul_le_mul_left _ hstep
      _ = a * (b ^ ts.length * draws.countP (passes ts)) := Nat.mul_left_comm _ _ _
      _ ≤ a * (a ^ ts.length * draws.length) := Nat.mul_le_mul_left _ (ih hrest)
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm a]

/-- The numerator of (a/b)^ℓ at common denominator b^m for ℓ ≤ m. -/
def cost (a b m ℓ : Nat) := b ^ (m - ℓ) * a ^ ℓ

theorem scaled_product_bound {draws : List Ω} {a b m : Nat} {ts : List (Ω → Bool)}
    (hsize : ts.length ≤ m) (h : ConditionalBound draws a b ts) :
    b ^ m * draws.countP (passes ts) ≤ cost a b m ts.length * draws.length := by
  have eq : b ^ m = b ^ (m - ts.length) * b ^ ts.length := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hsize]
  rw [eq, cost, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (product_bound h)

/-- Ordinary subadditivity of event counts, allowing overlaps and repeated draws. -/
theorem count_or_le (draws : List Ω) (P Q : Ω → Bool) :
    draws.countP (fun x => P x || Q x) ≤ draws.countP P + draws.countP Q := by
  induction draws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : P x <;> cases hq : Q x <;> simp <;> omega

/-- At least one witness passes. The pair-bad event is handled separately. -/
def anyWitness (ws : List W) (tests : W → List (Ω → Bool)) (x : Ω) : Bool :=
  ws.any (fun w => passes (tests w) x)

/-- The sum of witness costs, allowing different lengths and repeated templates. -/
def totalCost (ws : List W) (tests : W → List (Ω → Bool)) (a b m : Nat) : Nat :=
  (ws.map (fun w => cost a b m (tests w).length)).sum

/-- The union estimate, before adding the exceptional pair event. -/
theorem witness_union_bound {draws : List Ω} {ws : List W} {tests : W → List (Ω → Bool)}
    {a b m : Nat}
    (h : ∀ w ∈ ws, (tests w).length ≤ m ∧ ConditionalBound draws a b (tests w)) :
    b ^ m * draws.countP (anyWitness ws tests) ≤ totalCost ws tests a b m * draws.length := by
  induction ws with
  | nil =>
    unfold anyWitness
    simp [totalCost]
  | cons w ws ih =>
    obtain ⟨hsize, hcond⟩ := h w (by simp)
    have htail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have sub := Nat.mul_le_mul_left (b ^ m)
      (count_or_le draws (passes (tests w)) (anyWitness ws tests))
    rw [Nat.mul_add] at sub
    have hh := Nat.le_trans sub (Nat.add_le_add (scaled_product_bound hsize hcond) htail)
    unfold anyWitness at hh ⊢
    simpa only [totalCost, List.map_cons, List.sum_cons, Nat.add_mul, List.any_cons] using hh

/-- If the pair exception plus the sum of witness costs is less than one,
there is a draw avoiding both. All denominators have been cleared. -/
theorem exists_good {draws : List Ω} {ws : List W} {tests : W → List (Ω → Bool)}
    {pairBad : Ω → Bool} {a b m : Nat}
    (h : ∀ w ∈ ws, (tests w).length ≤ m ∧ ConditionalBound draws a b (tests w))
    (budget : b ^ m * draws.countP pairBad + totalCost ws tests a b m * draws.length
              < b ^ m * draws.length) :
    ∃ x ∈ draws, pairBad x = false ∧ ∀ w ∈ ws, passes (tests w) x = false := by
  have sub := Nat.mul_le_mul_left (b ^ m) (count_or_le draws pairBad (anyWitness ws tests))
  rw [Nat.mul_add] at sub
  have small := Nat.lt_of_le_of_lt
    (Nat.le_trans sub (Nat.add_le_add_left (witness_union_bound h) _)) budget
  apply Classical.byContradiction
  intro hn
  have hall : ∀ x ∈ draws, (pairBad x || anyWitness ws tests x) = true := by
    intro x hx
    cases hb : (pairBad x || anyWitness ws tests x) with
    | true => rfl
    | false =>
      obtain ⟨hp, hw⟩ := Bool.or_eq_false_iff.mp hb
      exact False.elim (hn ⟨x, hx, hp, by
        simpa only [anyWitness, List.any_eq_false, Bool.not_eq_true] using hw⟩)
  rw [List.countP_eq_length.mpr hall] at small
  exact Nat.lt_irrefl _ small

/-- A direct application to ruling out every bad placement on one draw.
The extraction hypothesis only requests a witness on pair-good draws where a bad
placement actually exists. The witness and placement may depend on the draw. -/
theorem exists_uniformly_good {Placement : Type z} {fails : Ω → Placement → Prop}
    {draws : List Ω} {ws : List W} {tests : W → List (Ω → Bool)}
    {pairBad : Ω → Bool} {a b m : Nat}
    (extract : ∀ x ∈ draws, pairBad x = false → ∀ y, fails x y →
        ∃ w ∈ ws, passes (tests w) x = true)
    (h : ∀ w ∈ ws, (tests w).length ≤ m ∧ FiberBound draws a b (tests w))
    (budget : b ^ m * draws.countP pairBad + totalCost ws tests a b m * draws.length
              < b ^ m * draws.length) :
    ∃ x ∈ draws, pairBad x = false ∧ ∀ y, ¬ fails x y := by
  have h' : ∀ w ∈ ws, (tests w).length ≤ m ∧ ConditionalBound draws a b (tests w) :=
    fun w hw => ⟨(h w hw).1, conditional_of_fibers (h w hw).2⟩
  obtain ⟨x, hx, hp, hnone⟩ := exists_good h' budget
  refine ⟨x, hx, hp, ?_⟩
  intro y hy
  obtain ⟨w, hw, hpass⟩ := extract x hx hp y hy
  exact Bool.false_ne_true ((hnone w hw).symm.trans hpass)

end Plank.UnionBound
