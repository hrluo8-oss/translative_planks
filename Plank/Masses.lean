module
public import Plank.Slab
public import Plank.Replacement

/-!
# Comparing the signed contribution with incidence counts

With probability 1/J a retained plank is widened by a factor of J.
A count linear in its width therefore gives a factor of at most two
when we sum the absolute values of signed contributions.
-/
@[expose] public section
namespace Plank.Lattice
open Replacement

/-- Narrow coverage minus expected wide coverage. -/
def value (J : Nat) (u : Vec3 Rat) (a r : Rat) (x : Z) : Rat :=
  I (slab u a r x) - (1/(J:Rat)) * I (slab u a ((J:Rat)*r) x)

variable {J Q : Nat} {u v : Vec3 Rat} {r d : Rat}

theorem base_radius (hJ : 0 < J) (hr : 1 ≤ r) : 1 ≤ (J:Rat)*r := by
  have j : 1 ≤ (J:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ J from hJ)
  have := Rat.mul_le_mul_of_nonneg_left hr (Rat.natCast_nonneg (a:=J))
  grind

theorem value_abs_le_one (Jpos : 0 < J) (u : Vec3 Rat) (a r : Rat) (x : Z) :
    (value J u a r x).abs ≤ 1 := by
  have hp := Rat.natCast_pos.mpr Jpos
  have he := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt hp)
  have hj : 1 ≤ (J:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ J from Jpos)
  have hb : 0 ≤ 1 / (J:Rat) := by apply Rat.le_of_mul_le_mul_right _ hp; grind
  have hb' : 1 / (J:Rat) ≤ 1 := by apply Rat.le_of_mul_le_mul_right _ hp; grind
  have hh (b : Bool) : 0 ≤ I b ∧ I b ≤ 1 := by unfold I; split <;> grind
  obtain ⟨h₁,h₂⟩ := hh (slab u a r x)
  obtain ⟨h₃,h₄⟩ := hh (slab u a ((J:Rat)*r) x)
  have := Rat.mul_nonneg hb h₃
  have := Rat.mul_le_mul_of_nonneg_left h₄ hb
  unfold value
  rcases Rat.le_total (a := 0) (b := I (slab u a r x) - (1/(J:Rat)) * I (slab u a ((J:Rat)*r) x)) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

theorem abs_times_le {x y : Rat} (hy : y.abs ≤ 1) : x*y ≤ x.abs := by
  have hy' : -1 ≤ y ∧ y ≤ 1 := by
    rcases Rat.le_total (a:=0) (b:=y) with h | h
    · rw [Rat.abs_of_nonneg h] at hy; grind
    · rw [Rat.abs_of_nonpos h] at hy; grind
  rcases Rat.le_total (a:=0) (b:=x) with h | h
  · have := Rat.mul_le_mul_of_nonneg_left hy'.2 h
    rw [Rat.abs_of_nonneg h]; grind
  · have := Rat.mul_le_mul_of_nonneg_left hy'.1 (show 0 ≤ -x by grind)
    rw [Rat.abs_of_nonpos h]; grind

theorem le_abs_times_abs (x y : Rat) : x*y ≤ x.abs*y.abs := by
  rcases Rat.le_total (a:=0) (b:=x) with hx | hx <;>
    rcases Rat.le_total (a:=0) (b:=y) with hy | hy
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy]; exact Rat.le_refl
  · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
    rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonneg hy]; grind
  · rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonpos hy]; grind

theorem incidence_sum (xs : List Z) (f : Z → Bool) :
    (xs.map fun x => I (f x)).sum = (xs.countP f : Rat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases h : f x <;> simp [I] <;> grind

theorem intersection_sum (xs : List Z) (f g : Z → Bool) :
    (xs.map fun x => I (f x) * I (g x)).sum = (xs.countP fun x => f x && g x : Rat) := by
  rw [← incidence_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases h : f x <;> cases k : g x <;> simp [I]

theorem sum_dom (xs : List Z) (f g : Z → Rat) (c : Rat)
    (h : ∀ x, f x ≤ c*g x) :
    (xs.map f).sum ≤ c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have := h x
    grind

private theorem sum_split (xs : List Z) (f g h : Z → Rat) (b : Rat)
    (he : ∀ x, f x ≤ g x + b*h x) :
    (xs.map f).sum ≤ (xs.map g).sum + b*(xs.map h).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have := he x
    grind

theorem abs_sum_le (xs : List Z) (a : Rat) (f : Z → Rat) {M : Rat}
    (hJ : 0 < J) (hf : ∀ x, 0 ≤ f x)
    (hn : (xs.map fun x => I (slab u a r x) * f x).sum ≤ M)
    (hw : (xs.map fun x => I (slab u a ((J:Rat)*r) x) * f x).sum ≤ (J:Rat) * M) :
    (xs.map fun x => (value J u a r x).abs * f x).sum ≤ 2*M := by
  have hp := Rat.natCast_pos.mpr hJ
  have he := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt hp)
  have hb : 0 ≤ 1 / (J:Rat) := by apply Rat.le_of_mul_le_mul_right _ hp; grind
  apply Rat.le_trans (sum_split xs _ (fun x => I (slab u a r x) * f x)
    (fun x => I (slab u a ((J:Rat)*r) x) * f x) (1/(J:Rat)) ?_)
  · have hh := Rat.mul_le_mul_of_nonneg_left hw hb
    rw [← Rat.mul_assoc, he, Rat.one_mul] at hh
    grind
  intro x
  have hh : (value J u a r x).abs ≤
      I (slab u a r x) + (1/(J:Rat))*I (slab u a ((J:Rat)*r) x) := by
    have hh (b : Bool) : 0 ≤ I b := by unfold I; split <;> grind
    have := hh (slab u a r x)
    have := Rat.mul_nonneg hb (hh (slab u a ((J:Rat)*r) x))
    rcases Rat.le_total (a:=0) (b:=value J u a r x) with h | h
    · rw [Rat.abs_of_nonneg h]; unfold value; grind
    · rw [Rat.abs_of_nonpos h]; unfold value; grind
  have := Rat.mul_le_mul_of_nonneg_right hh (hf x)
  grind

end Plank.Lattice
