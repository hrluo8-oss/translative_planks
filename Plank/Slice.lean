module
public import Std

/-!
# Counting integer points in the intersection of two strips

Fixing the other coordinates just changes the offsets. In this plane the
determinant bounds the number of occupied columns. Within each column the
first strip alone bounds the number of integer heights.
-/

@[expose] public section

namespace Plank.Slice

/-- Distinct integers of diameter at most R occupy at most 1 + R positions. -/
theorem length_le_of_diameter {xs : List Int} {R : Rat}
    (hn : xs.Nodup) (hr : 0 ≤ R)
    (h : ∀ i ∈ xs, ∀ j ∈ xs, j ≤ i → (i : Rat) - (j : Rat) ≤ R) :
    (xs.length : Rat) ≤ 1 + R := by
  by_cases he : xs = []
  · subst xs
    simp only [List.length_nil, Rat.natCast_ofNat]
    grind
  let lo := xs.min he
  let hi := xs.max he
  have hlo : lo ∈ xs := List.min_mem he
  have hhi : hi ∈ xs := List.max_mem he
  have horder : lo ≤ hi := List.min_le_of_mem hhi
  have hlen : xs.length ≤ (hi - lo).toNat + 1 := by
    let interval := (List.range ((hi - lo).toNat + 1)).map (fun k : Nat => lo + (k : Int))
    have hsub : xs ⊆ interval := by
      intro i hi'
      have hmin : lo ≤ i := List.min_le_of_mem hi'
      have hmax : i ≤ hi := List.le_max_of_mem hi'
      exact List.mem_map.mpr ⟨(i - lo).toNat, List.mem_range.mpr (by omega), by omega⟩
    simpa only [interval, List.length_map, List.length_range] using hn.length_le_of_subset hsub
  have ht := Rat.natCast_le_natCast.mpr hlen
  rw [Rat.natCast_add, Rat.natCast_ofNat, ← Rat.intCast_natCast (hi - lo).toNat,
      Int.toNat_of_nonneg (by omega), Rat.intCast_sub] at ht
  have hspan := h hi hhi lo hlo horder
  grind

/-- Count the good pairs in the Cartesian product, with the first index
varying by column. -/
def count (xs zs : List Int) (f : Int → Int → Bool) : Nat :=
  (xs.flatMap fun x => zs.map fun z => (x, z)).countP (fun q => f q.1 q.2)

/-- Charge only the columns that contain a good pair. -/
theorem count_le_columns {xs zs : List Int} {f : Int → Int → Bool} {T : Rat}
    (h : ∀ x ∈ xs, (zs.countP (f x) : Rat) ≤ T) :
    (count xs zs f : Rat) ≤ ((xs.filter fun x => zs.any (f x)).length : Rat) * T := by
  induction xs with
  | nil =>
    simp only [count, List.flatMap_nil, List.countP_nil, List.filter_nil,
      List.length_nil, Rat.natCast_ofNat, Rat.zero_mul]
    exact Rat.le_refl
  | cons x xs ih =>
    have hrow := h x List.mem_cons_self
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have eq : count (x :: xs) zs f = zs.countP (f x) + count xs zs f := by
      rw [count, List.flatMap_cons, List.countP_append, List.countP_map]
      rfl
    rw [eq, Rat.natCast_add, List.filter_cons]
    cases hx : zs.any (f x) with
    | false =>
      have hz : zs.countP (f x) = 0 := List.countP_eq_zero.mpr (List.any_eq_false.mp hx)
      simp only [hz, Rat.natCast_ofNat, Rat.zero_add, Bool.false_eq_true, ↓reduceIte]
      exact hrest
    | true =>
      simp only [↓reduceIte, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
      grind

/-- A pair of points in the same interval has signed difference at most twice
the half-width, even after multiplication by any scalar between zero and one. -/
private theorem interval_diff {x y r c : Rat} (hx : x.abs ≤ r) (hy : y.abs ≤ r)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : c * (x - y) ≤ 2 * r := by
  have hxr : x ≤ r := by
    rcases Rat.le_total (a := 0) (b := x) with h | h
    · rw [Rat.abs_of_nonneg h] at hx
      exact hx
    · rw [Rat.abs_of_nonpos h] at hx
      grind
  have hyr : -y ≤ r := by
    rcases Rat.le_total (a := 0) (b := y) with h | h
    · rw [Rat.abs_of_nonneg h] at hy
      grind
    · rw [Rat.abs_of_nonpos h] at hy
      exact hy
  have ha := Rat.mul_le_mul_of_nonneg_left (show x - y ≤ 2 * r by grind) h0
  have hb := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_trans Rat.abs_nonneg hx)
  grind

/-- Membership in the two strips, with arbitrary offsets a and b. -/
def good (ux uz vx vz a b r h : Rat) (x z : Int) : Bool :=
  decide ((ux * (x : Rat) + uz * (z : Rat) - a).abs ≤ r ∧
    (vx * (x : Rat) + vz * (z : Rat) - b).abs ≤ h)

variable {xs zs : List Int} {ux uz vx vz a b r h d S T : Rat}

/-- Eliminate the height by taking the determinant. -/
theorem x_span (hu : 1/2 ≤ uz ∧ uz ≤ 1) (hv : 1/2 ≤ vz ∧ vz ≤ 1)
    (hdet : d ≤ (ux * vz - uz * vx).abs) {x z x' z' : Int}
    (hp : good ux uz vx vz a b r h x z = true)
    (hq : good ux uz vx vz a b r h x' z' = true) (hle : x' ≤ x) :
    d * ((x : Rat) - (x' : Rat)) ≤ 2 * (r + h) := by
  obtain ⟨hp₁, hp₂⟩ := of_decide_eq_true hp
  obtain ⟨hq₁, hq₂⟩ := of_decide_eq_true hq
  have hx : 0 ≤ (x : Rat) - (x' : Rat) := by
    have := Rat.intCast_le_intCast.mpr hle
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hdet hx
  have hu0 : 0 ≤ uz := by grind
  have hv0 : 0 ≤ vz := by grind
  rcases Rat.le_total (a := 0) (b := ux * vz - uz * vx) with hsign | hsign
  · rw [Rat.abs_of_nonneg hsign] at hmul
    have h₁ := interval_diff hp₁ hq₁ hv0 hv.2
    have h₂ := interval_diff hq₂ hp₂ hu0 hu.2
    grind
  · rw [Rat.abs_of_nonpos hsign] at hmul
    have h₁ := interval_diff hq₁ hp₁ hv0 hv.2
    have h₂ := interval_diff hp₂ hq₂ hu0 hu.2
    grind

/-- Within a column, the first strip alone bounds the height difference. -/
theorem z_span (hu : 1/2 ≤ uz) {x z z' : Int}
    (hp : good ux uz vx vz a b r h x z = true)
    (hq : good ux uz vx vz a b r h x z' = true) (hle : z' ≤ z) :
    (z : Rat) - (z' : Rat) ≤ 4 * r := by
  have hz : 0 ≤ (z : Rat) - (z' : Rat) := by
    have := Rat.intCast_le_intCast.mpr hle
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hu hz
  have hspan := interval_diff (of_decide_eq_true hp).1 (of_decide_eq_true hq).1
    (show (0 : Rat) ≤ 1 by grind) Rat.le_refl
  grind

/-- The bound with any prescribed upper bounds S and T on the two spans. -/
theorem count_le_of_spans (hx : xs.Nodup) (hz : zs.Nodup)
    (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hu : 1/2 ≤ uz ∧ uz ≤ 1) (hv : 1/2 ≤ vz ∧ vz ≤ 1)
    (hd : 0 < d) (hdet : d ≤ (ux * vz - uz * vx).abs)
    (hS : 2 * (r + h) ≤ d * S) (hT : 4 * r ≤ T) :
    (count xs zs (good ux uz vx vz a b r h) : Rat) ≤ (1 + S) * (1 + T) := by
  let f := good ux uz vx vz a b r h
  have hS0 : 0 ≤ S := by
    apply Rat.le_of_mul_le_mul_left _ hd
    grind
  have hT0 : 0 ≤ T := by grind
  have hcols : ((xs.filter fun x => zs.any (f x)).length : Rat) ≤ 1 + S := by
    apply length_le_of_diameter (List.filter_sublist.nodup hx) hS0
    intro x h₁ x' h₂ hle
    obtain ⟨z, _, hp⟩ := List.any_eq_true.mp (List.mem_filter.mp h₁).2
    obtain ⟨z', _, hq⟩ := List.any_eq_true.mp (List.mem_filter.mp h₂).2
    apply Rat.le_of_mul_le_mul_left _ hd
    exact Rat.le_trans (x_span hu hv hdet hp hq hle) hS
  have hrow (x : Int) (_ : x ∈ xs) : (zs.countP (f x) : Rat) ≤ 1 + T := by
    rw [List.countP_eq_length_filter]
    apply length_le_of_diameter (List.filter_sublist.nodup hz) hT0
    intro z h₁ z' h₂ hle
    exact Rat.le_trans (z_span hu.1 (List.mem_filter.mp h₁).2 (List.mem_filter.mp h₂).2 hle) hT
  exact Rat.le_trans (count_le_columns hrow)
    (Rat.mul_le_mul_of_nonneg_right hcols (by grind))

/-- Discrete parallelogram bound, uniform over both offsets. -/
theorem count_le (hx : xs.Nodup) (hz : zs.Nodup)
    (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hu : 1/2 ≤ uz ∧ uz ≤ 1) (hv : 1/2 ≤ vz ∧ vz ≤ 1)
    (hd : 0 < d) (hdet : d ≤ (ux * vz - uz * vx).abs) :
    (count xs zs (good ux uz vx vz a b r h) : Rat) ≤
      (1 + 2 * (r + h) / d) * (1 + 4 * r) := by
  apply count_le_of_spans hx hz hr hh hu hv hd hdet _ Rat.le_refl
  rw [Rat.mul_comm d, Rat.div_mul_cancel (Rat.ne_of_lt hd).symm]
  exact Rat.le_refl

end Plank.Slice
