module
public import Plank.Slice

/-!
# Counting strips when only one vertical coefficient is fixed

The first strip has vertical coefficient one. The second may be parallel
to the vertical axis. A column of size t satisfies both t ≤ 1 + 2r and
|vz| t ≤ 1 + 2h. These two inequalities pay for the two terms in the
bound on the number of occupied columns.
-/

@[expose] public section
namespace Plank.GeneralSlice
open Slice

private theorem interval_diff {x y r : Rat} (hx : x.abs ≤ r) (hy : y.abs ≤ r) :
    x - y ≤ 2 * r := by
  rcases Rat.le_total (a := 0) (b := x) with hx' | hx' <;>
    rcases Rat.le_total (a := 0) (b := y) with hy' | hy'
  · rw [Rat.abs_of_nonneg hx'] at hx
    rw [Rat.abs_of_nonneg hy'] at hy
    grind
  · rw [Rat.abs_of_nonneg hx'] at hx
    rw [Rat.abs_of_nonpos hy'] at hy
    grind
  · rw [Rat.abs_of_nonpos hx'] at hx
    rw [Rat.abs_of_nonneg hy'] at hy
    grind
  · rw [Rat.abs_of_nonpos hx'] at hx
    rw [Rat.abs_of_nonpos hy'] at hy
    grind

private theorem signed_diff {x y r c : Rat} (hx : x.abs ≤ r) (hy : y.abs ≤ r) :
    c * (x - y) ≤ 2 * r * c.abs := by
  rcases Rat.le_total (a := 0) (b := c) with hc | hc
  · rw [Rat.abs_of_nonneg hc, Rat.mul_comm c]
    exact Rat.mul_le_mul_of_nonneg_right (interval_diff hx hy) hc
  · rw [Rat.abs_of_nonpos hc]
    have := Rat.mul_le_mul_of_nonneg_right (interval_diff hy hx) (show 0 ≤ -c by grind)
    grind

variable {xs zs : List Int} {ux uz vx vz a b r h d : Rat}

private theorem x_span (hu : uz = 1)
    (hdet : d ≤ (ux * vz - uz * vx).abs) {x z x' z' : Int}
    (hp : good ux uz vx vz a b r h x z = true)
    (hq : good ux uz vx vz a b r h x' z' = true) (hle : x' ≤ x) :
    d * ((x : Rat) - (x' : Rat)) ≤ 2 * (r * vz.abs + h) := by
  subst uz
  obtain ⟨hp₁, hp₂⟩ := of_decide_eq_true hp
  obtain ⟨hq₁, hq₂⟩ := of_decide_eq_true hq
  have hx : 0 ≤ (x : Rat) - (x' : Rat) := by
    have := Rat.intCast_le_intCast.mpr hle
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hdet hx
  rcases Rat.le_total (a := 0) (b := ux * vz - 1 * vx) with hsign | hsign
  · rw [Rat.abs_of_nonneg hsign] at hmul
    have h₁ := signed_diff (c := vz) hp₁ hq₁
    have h₂ := interval_diff hq₂ hp₂
    grind
  · rw [Rat.abs_of_nonpos hsign] at hmul
    have h₁ := signed_diff (c := vz) hq₁ hp₁
    have h₂ := interval_diff hp₂ hq₂
    grind

private theorem scaled_length {ys : List Int} {c H : Rat}
    (hy : ys.Nodup) (hc : 0 ≤ c) (hh : 0 ≤ H)
    (h : ∀ i ∈ ys, ∀ j ∈ ys, j ≤ i → c * ((i : Rat) - (j : Rat)) ≤ H) :
    c * (ys.length : Rat) ≤ c + H := by
  by_cases hzero : c = 0
  · rw [hzero, Rat.zero_mul, Rat.zero_add]
    exact hh
  have hc' : 0 < c := by grind
  have he : c * (H / c) = H := by
    rw [Rat.mul_comm c, Rat.div_mul_cancel hzero]
  have h0 : 0 ≤ H / c := by
    apply Rat.le_of_mul_le_mul_left _ hc'
    grind
  have hs : (ys.length : Rat) ≤ 1 + H / c := by
    apply length_le_of_diameter hy h0
    intro i hi j hj hle
    apply Rat.le_of_mul_le_mul_left _ hc'
    rw [he]
    exact h i hi j hj hle
  have := Rat.mul_le_mul_of_nonneg_left hs hc
  grind

private theorem col_bound (hu : uz = 1) (hv : -1 ≤ vz ∧ vz ≤ 1)
    (hz : zs.Nodup) (hr : 1 ≤ r) (hh : 1 ≤ h) (x : Int) :
    let t := (zs.countP (good ux uz vx vz a b r h x) : Rat)
    t ≤ 3*r ∧ vz.abs * t ≤ 3*h := by
  subst uz
  dsimp only
  rw [List.countP_eq_length_filter]
  constructor
  · apply Rat.le_trans (b := 1 + 2*r) _ (by grind)
    apply length_le_of_diameter (List.filter_sublist.nodup hz) (by grind)
    intro i hi j hj _
    have hp := (of_decide_eq_true (List.mem_filter.mp hi).2).1
    have hq := (of_decide_eq_true (List.mem_filter.mp hj).2).1
    have := interval_diff hp hq
    grind
  · have hv1 : vz.abs ≤ 1 := by
      rcases Rat.le_total (a := 0) (b := vz) with hv' | hv'
      · rw [Rat.abs_of_nonneg hv']; exact hv.2
      · rw [Rat.abs_of_nonpos hv']; grind
    apply Rat.le_trans (b := vz.abs + 2*h) _ (by grind)
    apply scaled_length (List.filter_sublist.nodup hz) Rat.abs_nonneg (by grind)
    intro i hi j hj _
    have hp := (of_decide_eq_true (List.mem_filter.mp hi).2).2
    have hq := (of_decide_eq_true (List.mem_filter.mp hj).2).2
    rcases Rat.le_total (a := 0) (b := vz) with hv' | hv'
    · rw [Rat.abs_of_nonneg hv']
      have := interval_diff hp hq
      grind
    · rw [Rat.abs_of_nonpos hv']
      have := interval_diff hq hp
      grind

/-- The two strips may have either order of widths. -/
theorem count_le (hx : xs.Nodup) (hz : zs.Nodup)
    (hu : uz = 1) (hv : -1 ≤ vz ∧ vz ≤ 1)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (ux * vz - uz * vx).abs) :
    (count xs zs (good ux uz vx vz a b r h) : Rat) ≤ 25 * r * h / d := by
  let f := good ux uz vx vz a b r h
  let S := 2 * (r * vz.abs + h)
  have hr0 : 0 ≤ r := by grind
  have hh0 : 0 ≤ h := by grind
  have hS : 0 ≤ S := by
    have := Rat.mul_nonneg hr0 (Rat.abs_nonneg (x:=vz))
    unfold S
    grind
  have hpos : 0 < d + S := by grind
  have hcols : ((xs.filter fun x => zs.any (f x)).length : Rat) ≤ 1 + S/d := by
    have h0 : 0 ≤ S/d := by
      apply Rat.le_of_mul_le_mul_right _ hd
      rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
      exact hS
    apply length_le_of_diameter (List.filter_sublist.nodup hx) h0
    intro x h₁ x' h₂ hle
    obtain ⟨z, _, hp⟩ := List.any_eq_true.mp (List.mem_filter.mp h₁).2
    obtain ⟨z', _, hq⟩ := List.any_eq_true.mp (List.mem_filter.mp h₂).2
    apply Rat.le_of_mul_le_mul_left _ hd
    rw [Rat.mul_comm d (S/d), Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    exact x_span hu hdet hp hq hle
  have hrow (x : Int) (_ : x ∈ xs) :
      (zs.countP (f x) : Rat) ≤ 25 * r * h / (d + S) := by
    apply Rat.le_of_mul_le_mul_right _ hpos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hpos)]
    obtain ⟨h₁,h₂⟩ := col_bound (ux:=ux) (vx:=vx) (a:=a) (b:=b) hu hv hz hr hh x
    have hm := Rat.mul_le_mul_of_nonneg_right (show d ≤ h by grind)
      (Rat.natCast_nonneg (a:=zs.countP (f x)))
    have hfr := Rat.mul_le_mul_of_nonneg_left h₁ hh0
    have hfh := Rat.mul_le_mul_of_nonneg_left h₂ hr0
    have := Rat.mul_nonneg hr0 hh0
    unfold f S at *
    grind
  have hT : 0 ≤ 25 * r * h / (d + S) := by
    apply Rat.le_of_mul_le_mul_right _ hpos
    rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hpos)]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) hr0) hh0
  apply Rat.le_trans (count_le_columns hrow)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcols hT)
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  have he : (1 + S/d)*d = d + S := by
    rw [Rat.add_mul, Rat.one_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  calc
    _ = 25 * r * h / (d + S) * ((1 + S/d)*d) := by grind
    _ ≤ _ := by rw [he, Rat.div_mul_cancel (Rat.ne_of_gt hpos)]; exact Rat.le_refl

end Plank.GeneralSlice
