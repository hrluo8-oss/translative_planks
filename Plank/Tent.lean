module
public import Plank.Lattice

/-!
# Triangular masses on a finite lattice box

Each factor of the mass vanishes outside the inner interval. Translating
by at most Q lattice units in every coordinate therefore leaves room for
reindexing sums in the larger box, without any boundary terms.
-/
@[expose] public section
namespace Plank.Lattice

theorem box_nodup (Q : Nat) : (box Q).Nodup := by
  unfold box List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h he => h (congrArg Vec3.z he)) (axis_nodup Q)
    · refine List.Pairwise.imp ?_ (axis_nodup Q)
      intro j k hjk x hx y hy he
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact hjk (congrArg Vec3.y he)
  · refine List.Pairwise.imp ?_ (axis_nodup Q)
    intro i j hij x hx y hy he
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hy
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
    exact hij (congrArg Vec3.x he)

theorem tent_nonneg (Q : Nat) (i : Int) : 0 ≤ tent Q i := Rat.natCast_nonneg

theorem tent_le (Q : Nat) (i : Int) : tent Q i ≤ (Q:Rat) :=
  Rat.natCast_le_natCast.mpr (Nat.sub_le _ _)

theorem wt_nonneg (Q : Nat) (x : Z) : 0 ≤ wt Q x :=
  Rat.mul_nonneg (Rat.mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)) (tent_nonneg _ _)

private theorem product_bound {a b A B : Rat}
    (hb : 0 ≤ b) (hA : 0 ≤ A) (ha : a ≤ A) (hb' : b ≤ B) : a*b ≤ A*B :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha hb) (Rat.mul_le_mul_of_nonneg_left hb' hA)

theorem wt_le (Q : Nat) (x : Z) : wt Q x ≤ (Q:Rat)^3 := by
  have hh := product_bound (tent_nonneg Q x.y) Rat.natCast_nonneg (tent_le Q x.x) (tent_le Q x.y)
  have := product_bound (tent_nonneg Q x.z) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    hh (tent_le Q x.z)
  unfold wt
  grind

theorem support {Q : Nat} {x : Z} (h : wt Q x ≠ 0) :
    x.x.natAbs ≤ Q ∧ x.y.natAbs ≤ Q ∧ x.z.natAbs ≤ Q := by
  have ht (i : Int) (hi : Q < i.natAbs) : tent Q i = 0 := by
    unfold tent
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)]
    rfl
  unfold wt at h
  refine ⟨Nat.le_of_not_lt (fun hi => h ?_), Nat.le_of_not_lt (fun hi => h ?_),
    Nat.le_of_not_lt (fun hi => h ?_)⟩
  · rw [ht _ hi,Rat.zero_mul,Rat.zero_mul]
  · rw [ht _ hi,Rat.mul_zero,Rat.zero_mul]
  · rw [ht _ hi,Rat.mul_zero]

private theorem perm_sum {xs ys : List Rat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

private theorem filter_sum {Q : Nat} (xs : List Z) (f : Z → Rat)
    (hf : ∀ x, wt Q x = 0 → f x = 0) :
    (xs.map f).sum = ((xs.filter (fun x => decide (wt Q x ≠ 0))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : wt Q x = 0
    · simp only [List.filter_cons, hx, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hf x hx, Rat.zero_add, ih]
    · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.map_cons, List.sum_cons, ih]

/-- The support, and each of its translates under consideration, lies in the box. -/
theorem reindex (Q : Nat) (b : Z)
    (hb : b.x.natAbs ≤ Q ∧ b.y.natAbs ≤ Q ∧ b.z.natAbs ≤ Q)
    (f : Z → Rat) (hf : ∀ x, wt Q x = 0 → f x = 0) :
    ((box Q).map (fun x => f (add x b))).sum = ((box Q).map f).sum := by
  let ys := (box Q).map (fun x => add x b)
  have hnd : ys.Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (box_nodup Q)
    rintro ⟨i,j,k⟩ ⟨r,s,t⟩ h h'
    simp only [add,Vec3.mk.injEq] at h'
    exact h (by simp only [Vec3.mk.injEq]; omega)
  let pos : Z → Bool := fun x => decide (wt Q x ≠ 0)
  have hp : (ys.filter pos).Perm ((box Q).filter pos) := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist hnd)
      (List.Nodup.sublist List.filter_sublist (box_nodup Q))).mpr
    intro x
    simp only [List.mem_filter, pos, decide_eq_true_eq]
    constructor
    · intro h
      have hx := support h.2
      exact ⟨mem_box.mpr (by omega), h.2⟩
    · intro h
      have hx := support h.2
      let z : Z := ⟨x.x-b.x, x.y-b.y, x.z-b.z⟩
      have hz : z ∈ box Q := by
        rw [mem_box]
        dsimp [z]
        omega
      exact ⟨List.mem_map.mpr ⟨z,hz,by simp [z,add]⟩,h.2⟩
  have hs := perm_sum (hp.map f)
  rw [← filter_sum ys f hf, ← filter_sum (box Q) f hf] at hs
  simpa only [ys, List.map_map,Function.comp_def] using hs

private theorem abs_cast (i : Int) : (i.natAbs:Rat) = (i:Rat).abs := by
  rw [← Rat.intCast_natCast]
  by_cases hi : 0 ≤ i
  · rw [Int.natAbs_of_nonneg hi, Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr hi)]
  · have hn : i ≤ 0 := by omega
    rw [Int.ofNat_natAbs_of_nonpos hn, Rat.intCast_neg,
      Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr hn)]

private theorem tent_step (Q : Nat) (x b : Int) {t : Rat} (h : (b:Rat).abs ≤ t) :
    -t ≤ tent Q (x+b) - tent Q x ∧ tent Q (x+b) - tent Q x ≤ t := by
  have h₁ := Rat.natCast_le_natCast.mpr
    (show Q - (x+b).natAbs ≤ Q - x.natAbs + b.natAbs by omega)
  have h₂ := Rat.natCast_le_natCast.mpr
    (show Q - x.natAbs ≤ Q - (x+b).natAbs + b.natAbs by omega)
  rw [Rat.natCast_add, abs_cast] at h₁ h₂
  unfold tent
  grind

private theorem step (Q : Nat) (x b y z : Int) {t : Rat} (h : (b:Rat).abs ≤ t) :
    let u := tent Q y * tent Q z * (tent Q (x+b) - tent Q x);
    -((Q:Rat)^2*t) ≤ u ∧ u ≤ (Q:Rat)^2*t := by
  have ht := Rat.le_trans Rat.abs_nonneg h
  have hp := Rat.mul_nonneg (tent_nonneg Q y) (tent_nonneg Q z)
  have hb := product_bound (tent_nonneg Q z) Rat.natCast_nonneg (tent_le Q y) (tent_le Q z)
  have hq := Rat.mul_le_mul_of_nonneg_right hb ht
  obtain ⟨hl,hr⟩ := tent_step Q x b h
  have h₁ := Rat.mul_le_mul_of_nonneg_left hl hp
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr hp
  dsimp
  grind

/-- Change the three coordinates one at a time. Each change affects one
factor by at most t and leaves both other factors bounded by Q. -/
theorem wt_lipschitz (Q : Nat) (x b : Z) {t : Rat}
    (hx : (b.x:Rat).abs ≤ t) (hy : (b.y:Rat).abs ≤ t) (hz : (b.z:Rat).abs ≤ t) :
    (wt Q (add x b) - wt Q x).abs ≤ 3*(Q:Rat)^2*t := by
  have h₁ := step Q x.x b.x x.y x.z hx
  have h₂ := step Q x.y b.y (x.x+b.x) x.z hy
  have h₃ := step Q x.z b.z (x.x+b.x) (x.y+b.y) hz
  dsimp only [wt,add] at *
  rcases Rat.le_total (a := 0) (b := tent Q (x.x+b.x)*tent Q (x.y+b.y)*tent Q (x.z+b.z) -
    tent Q x.x * tent Q x.y * tent Q x.z) with h|h
  · rw [Rat.abs_of_nonneg h]
    grind
  · rw [Rat.abs_of_nonpos h]
    grind

private def flank (Q n : Nat) : Rat :=
  ((List.range n).map (fun i => (((Q-(i+1)):Nat):Rat))).sum

private theorem flank_succ (Q n : Nat) :
    flank Q (n+1) = flank Q n + (((Q-(n+1)):Nat):Rat) := by
  unfold flank
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_singleton]

private theorem flank_partial (Q n : Nat) (hn : n ≤ Q) :
    2 * flank Q n + (n:Rat) * ((n:Rat)+1) = 2 * (Q:Rat) * n := by
  induction n with
  | zero =>
    change 2 * (0:Rat) + 0 * (0+1) = 2 * (Q:Rat) * 0
    grind
  | succ n ih =>
    have h := ih (by omega)
    have hs := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel hn)
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at hs
    rw [flank_succ, Rat.natCast_add]
    grind

private theorem flank_stable (Q n : Nat) : flank Q (Q+n) = flank Q Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, flank_succ, ih, Nat.sub_eq_zero_of_le (by omega)]
    exact Rat.add_zero _

/-- A one-dimensional tent has mass Q². -/
theorem tent_sum (Q : Nat) : ((axis Q).map (tent Q)).sum = (Q:Rat)^2 := by
  have hp : (tent Q ∘ fun i : Nat => (i:Int)+1) =
      (fun i : Nat => (((Q-(i+1)):Nat):Rat)) := by
    funext i
    simp only [Function.comp_apply,tent, show ((i:Int)+1).natAbs = i+1 by omega]
  have hn : (tent Q ∘ fun i : Nat => -((i:Int)+1)) =
      (fun i : Nat => (((Q-(i+1)):Nat):Rat)) := by
    funext i
    simp only [Function.comp_apply,tent, show (-((i:Int)+1)).natAbs = i+1 by omega]
  simp only [axis,List.map_cons,List.map_append,List.map_map,hp,hn,List.sum_cons,List.sum_append]
  change (Q:Rat) + (flank Q (2*Q) + flank Q (2*Q)) = (Q:Rat)^2
  rw [show 2*Q = Q+Q by omega, flank_stable]
  have := flank_partial Q Q (Nat.le_refl Q)
  grind

private theorem separate {α β : Type} (xs : List α) (g : α → List β) (f : β → Rat) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem factor {α : Type} (xs : List α) (f g : α → Rat) (c : Rat)
    (h : ∀ x, f x = c * g x) : (xs.map f).sum = c * (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,h]
    grind

private theorem slice_sum (Q : Nat) (i : Int) :
    (((axis Q).flatMap (fun j => (axis Q).map (fun k => (⟨i,j,k⟩:Z)))).map (wt Q)).sum =
      (Q:Rat)^4 * tent Q i := by
  rw [separate, factor _ _ (tent Q) (tent Q i * (Q:Rat)^2) _, tent_sum]
  · grind
  intro j
  rw [List.map_map, factor _ _ (tent Q) (tent Q i * tent Q j) _, tent_sum]
  · grind
  exact fun _ => rfl

/-- The product of three integer tents has mass Q⁶. -/
theorem wt_sum (Q : Nat) : ((box Q).map (wt Q)).sum = (Q:Rat)^6 := by
  unfold box
  rw [separate, factor _ _ (tent Q) ((Q:Rat)^4) (slice_sum Q), tent_sum]
  grind

end Plank.Lattice
