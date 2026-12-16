module

public import Plank.UnionBound

/-!
# Finite product draws and conditioning on one coordinate

Enumerate all n-tuples with the multiplicities induced by a list of directions.
For a fixed index, these tuples can be regrouped into fibers by holding all
other coordinates fixed. This gives the one-test bounds of UnionBound from
bounds on single directions, even when a test uses shared sample coordinates.
-/

@[expose] public section

namespace Plank.Product

universe u v w
variable {D : Type u} {Y : Type v} {Z : Type w} {n a b : Nat}

/-- Prepend one entry to a tuple. -/
def prepend (u : D) (x : Fin n → D) : Fin (n+1) → D :=
  Fin.cases (motive := fun _ => D) u x

/-- Draw every coordinate independently from the same finite list. -/
def draws (us : List D) : (n : Nat) → List (Fin n → D)
  | 0 => [Fin.elim0]
  | n+1 => us.flatMap fun u => (draws us n).map (prepend u)

/-- Resample just the coordinate i. -/
def update (x : Fin n → D) (i : Fin n) (u : D) : Fin n → D :=
  fun j => if j = i then u else x j

@[simp] theorem update_self (x : Fin n → D) (i : Fin n) (u : D) : update x i u i = u := by
  simp [update]

theorem update_other (x : Fin n → D) (i : Fin n) (u : D) {j : Fin n} (hj : j ≠ i) :
    update x i u j = x j := by
  simp [update, hj]

private theorem length_cross (us : List D) (ys : List Y) (f : D → Y → Z) :
    (us.flatMap (fun u => ys.map (f u))).length = us.length * ys.length := by
  induction us with
  | nil => simp
  | cons u us ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem draws_length (us : List D) (n : Nat) :
    (draws us n).length = us.length ^ n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [draws, length_cross, ih, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem mem_draws {x : Fin n → D} {us : List D} :
    x ∈ draws us n ↔ ∀ i, x i ∈ us := by
  induction n with
  | zero =>
    have h : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by simp [draws, h]⟩
  | succ n ih =>
    rw [draws, List.mem_flatMap, Fin.forall_fin_succ]
    constructor
    · rintro ⟨d, hd, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      simpa [prepend] using And.intro hd (ih.mp hy)
    · rintro ⟨h0, ht⟩
      refine ⟨x 0, h0, List.mem_map.mpr ⟨fun i => x i.succ, ih.mpr ht, ?_⟩⟩
      funext j
      cases j using Fin.cases <;> simp [prepend]

private theorem update_zero (u : D) (x : Fin n → D) (v : D) :
    update (prepend u x) 0 v = prepend v x := by
  funext j
  cases j using Fin.cases <;> simp [update, prepend, Fin.succ_ne_zero]

private theorem update_succ (u : D) (x : Fin n → D) (i : Fin n) (v : D) :
    update (prepend u x) i.succ v = prepend u (update x i v) := by
  funext j
  cases j using Fin.cases <;> simp [update, prepend, Ne.symm (Fin.succ_ne_zero i)]

private theorem flatMap_perm (xs : List D) (f g : D → List Y) (h : ∀ x, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x).append ih

/-- Move each head element to the front of its own row. -/
private theorem interleave (xs : List D) (g : D → Y) (f : D → List Y) :
    (xs.map g ++ xs.flatMap f).Perm (xs.flatMap (fun x => g x :: f x)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    apply List.Perm.cons
    rw [← List.append_assoc]
    apply List.Perm.trans (List.Perm.append_right _ List.perm_append_comm)
    rw [List.append_assoc]
    exact ih.append_left _

/-- Row-major and column-major traversal give the same unweighted list up to order. -/
private theorem transpose (xs : List D) (ys : List Y) (f : D → Y → Z) :
    (xs.flatMap (fun x => ys.map (f x))).Perm
      (ys.flatMap (fun y => xs.map (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    exact (ih.append_left _).trans (interleave ys (f x) _)

/-- Regroup the product by all coordinates except i. Each representative x
contributes exactly one fiber, enumerated by replacing x i with each u in us. -/
theorem coordinate_fibers (us : List D) (i : Fin n) :
    ∃ bases : List (Fin n → D),
      (draws us n).Perm (bases.flatMap fun x => us.map (update x i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      by_cases h : us = []
      · subst us
        exact ⟨[], by simp [draws]⟩
      obtain ⟨u, _⟩ := List.exists_mem_of_ne_nil us h
      refine ⟨(draws us n).map (prepend u), ?_⟩
      simp only [draws, List.flatMap_map]
      have hup (y : Fin n → D) : update (prepend u y) 0 = fun v => prepend v y := by
        funext v
        exact update_zero u y v
      simp only [hup]
      exact transpose us (draws us n) prepend
    | succ i =>
      obtain ⟨bases, h⟩ := ih i
      refine ⟨us.flatMap fun u => bases.map (prepend u), ?_⟩
      simp only [draws, List.flatMap_assoc, List.flatMap_map]
      apply flatMap_perm
      intro u
      have hup (y : Fin n → D) : update (prepend u y) i.succ = fun v => prepend u (update y i v) := by
        funext v
        exact update_succ u y i v
      simpa only [List.map_flatMap, List.map_map, Function.comp_def, hup]
        using h.map (prepend u)

/-- Distinct tested coordinates give the single-test fiber estimate.
The other coordinates, including any shared sample, may influence test i.
Only the remaining tests must stay fixed when resampling i. -/
theorem fiber_bound (us : List D) {U : List (Fin n)} (hn : U.Nodup)
    (test : Fin n → (Fin n → D) → Bool)
    (hcount : ∀ i ∈ U, ∀ x : Fin n → D,
      b * us.countP (fun u => test i (update x i u)) ≤ a * us.length)
    (hstable : ∀ i ∈ U, ∀ j ∈ U, j ≠ i → ∀ (x : Fin n → D) (u : D),
      test j (update x i u) = test j x) :
    UnionBound.FiberBound (draws us n) a b (U.map test) := by
  induction U with
  | nil => exact True.intro
  | cons i U ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hn
    have htail := ih hu
      (fun j hj => hcount j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => hstable j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    obtain ⟨bases, hp⟩ := coordinate_fibers us i
    rw [List.flatMap_def] at hp
    refine ⟨⟨_, hp, ?_⟩, htail⟩
    intro f hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    constructor
    · rw [List.countP_map, List.length_map]
      exact hcount i (by simp) x
    · refine ⟨UnionBound.passes (U.map test) x, ?_⟩
      intro y hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
      apply Bool.eq_iff_iff.mpr
      simp only [UnionBound.passes, List.all_map, List.all_eq_true, Function.comp_apply]
      have hs (j : Fin n) (hj : j ∈ U) : test j (update x i u) = test j x :=
        hstable i (by simp) j (List.mem_cons_of_mem _ hj) (fun he => hi (he ▸ hj)) x u
      constructor
      · intro h j hj
        rw [← hs j hj]
        exact h j hj
      · intro h j hj
        rw [hs j hj]
        exact h j hj

end Plank.Product
