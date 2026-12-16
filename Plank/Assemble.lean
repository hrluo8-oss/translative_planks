module
public import Plank.Rows
public import Plank.Numeric
public import Plank.Reduction
import all Plank.Direction

/-!
# The finite comparison from two geometric inequalities

The input bounds concern unnormalized sums over the point list. The comparison
uses those sums for changes in coverage and averages for correlations. This
file handles both normalizations and all factors from the number of directions.
-/
@[expose] public section
namespace Plank.Rows

open Sampling Scale Shells
set_option exponentiation.threshold 2048

variable {X G : Type}

private theorem osc_nonneg (xs : List X) (d : X → Rat) (w : X → Unit → Bool) :
    0 ≤ oscillation xs d w () := by
  unfold oscillation weighted
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := Rat.mul_nonneg (Rat.abs_nonneg (x:=d x)) (show (0:Rat) ≤
      (if w x () then 2 else 0) by split <;> grind)
    grind

private theorem square_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hxy hx
  have h₂ := Rat.mul_le_mul_of_nonneg_left hxy (Rat.le_trans hx hxy)
  grind

private theorem sq_fraction {x t H d : Rat} (hx : 0 ≤ x) (ht : 0 < t)
    (hd : 0 < d) (h : x*d ≤ t*H) : x^2/t^2 ≤ H^2/d^2 := by
  have hs := square_le (Rat.mul_nonneg hx (Rat.le_of_lt hd)) h
  have ht2 : 0 < t^2 := Rat.pow_pos ht
  have hd2 : 0 < d^2 := Rat.pow_pos hd
  apply Rat.le_of_mul_le_mul_right _ ht2
  apply Rat.le_of_mul_le_mul_right _ hd2
  calc
    _ = x^2*d^2 := by rw [Rat.div_mul_cancel (Rat.ne_of_gt ht2)]
    _ = (x*d)^2 := (Lean.Grind.CommSemiring.mul_pow x d 2).symm
    _ ≤ (t*H)^2 := hs
    _ = t^2 * H^2 := Lean.Grind.CommSemiring.mul_pow _ _ _
    _ = _ := by rw [Rat.mul_comm (H^2/d^2), Rat.mul_assoc (t^2),
                   Rat.div_mul_cancel (Rat.ne_of_gt hd2)]

private theorem scaled_osc {x a b m d : Rat} (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hd : 0 < d)
    (h : x ≤ m/(a*d)) : x^2 / (m/(a*b))^2 ≤ b^2/d^2 := by
  apply sq_fraction hx (div_pos hm (Rat.mul_pos ha hb)) hd
  apply Rat.le_of_mul_le_mul_right _ ha
  calc
    x*d*a = x*(a*d) := by grind
    _ ≤ m/(a*d)*(a*d) := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos ha hd))
    _ = m := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos ha hd))
    _ = m/(a*b)*(a*b) := (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos ha hb))).symm
    _ = _ := by grind

private theorem osc_cost {s : Nat} {x : Rat} {u v : Point} {size : Nat}
    (hm : 0 < size) (hx : 0 ≤ x)
    (h : x ≤ (size:Rat)/((T s:Rat)^488 * dist u v)) :
    x^2 / (params s size).t^2 ≤ cost s u v := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hc := scaled_osc hx (Rat.pow_pos (n:=488) ht) (Rat.pow_pos (n:=112) ht)
    (Rat.natCast_pos.mpr hm) (dist_pos u v) h
  have he : ((T s:Rat)^112)^2 = (T s:Rat)^224 := by
    rw [show ∀ z:Rat, z^2=z*z by intro z; grind, ← Lean.Grind.Semiring.pow_add]
  rw [he, ← Lean.Grind.Semiring.pow_add] at hc
  exact hc

private theorem normalized {m : Rat} (hm : 0 < m) (a : Rat) :
    1/m * (m / a) = 1/a := by
  rw [Rat.div_def m, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hm),
    Rat.div_def (1:Rat) a]

private theorem normalize_bound {m a d x : Rat} (hm : 0 < m) (ha : 0 < a) (hd : 0 < d)
    (h : x ≤ m/(a*d)) : 1/m*x ≤ (1/a)/d := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (div_pos (by grind) hm)))
  rw [normalized hm]
  apply Rat.le_of_mul_le_mul_right _ hd
  apply Rat.le_of_mul_le_mul_right _ ha
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.div_mul_cancel (Rat.ne_of_gt ha),
    Rat.mul_assoc, Rat.mul_comm d a, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos ha hd))]
  exact Rat.le_refl

private theorem threshold {b a : Rat} (hb : 0 < b) (ha : 0 < a) :
    b*(1/(b*a*a)) ≤ 1*(1/a)*(1/a) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (Rat.mul_pos hb ha) ha)
  calc
    _ = b*1 := by rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos hb ha) ha))]
    _ = b*(1/a*a)*(1/a*a) := by rw [Rat.div_mul_cancel (Rat.ne_of_gt ha), Rat.mul_one, Rat.mul_one]
    _ ≤ _ := Std.le_of_eq (by grind)

private theorem geometry {s : Nat} (points : List X) (off : List G) (d : Point → G → X → Rat)
    (hl : 0 < points.length)
    (h : ∀ u ∈ grid (n s), ∀ v ∈ grid (n s), ∀ g ∈ off, ∀ j ∈ off,
        weighted points (d u g) (d v j) ≤ (points.length:Rat) / ((T s:Rat)^488 * dist u v ^ 2)) :
    SingleTest.Geometry points (grid (n s)) off d (params s points.length).a 1 (B s) := by
  have hm := Rat.natCast_pos.mpr hl
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hp : 0 < (params s points.length).a := div_pos hm (Rat.pow_pos ht)
  have hq : 0 < 1/(points.length:Rat) := div_pos (by grind) hm
  refine ⟨Rat.le_of_lt hp,1/(points.length:Rat),1/(T s:Rat)^1320,corr s,hq,
    Rat.div_mul_cancel (Rat.ne_of_gt hm),Rat.mul_pos hq hp,
    Rat.le_of_lt (div_pos (by grind) (Rat.pow_pos ht)),
    fun u _ v _ => Rat.le_of_lt (corr_pos _ u v),?_,corr_budget s,?_⟩
  · intro u hu v hv g hg j hj
    exact normalize_bound hm (Rat.pow_pos ht) (Rat.pow_pos (dist_pos u v)) (h u hu v hv g hg j hj)
  · simp only [params,normalized hm,B,Rat.natCast_pow,Rat.natCast_ofNat]
    have ht' := threshold (Rat.pow_pos (n:=120) ht) (Rat.pow_pos (n:=600) ht)
    simp only [← Lean.Grind.Semiring.pow_add] at ht'
    exact ht'

/-- Only one-plank and two-plank estimates remain as hypotheses. -/
theorem localData (s : Nat) (points : List X) (grid : List G)
    (hit wide : Point → G → X → Bool)
    (hne : points ≠ [])
    (nested : ∀ u ∈ Shells.grid (n s), ∀ g ∈ grid, ∀ x, hit u g x = true → wide u g x = true)
    (average : ∀ u ∈ Shells.grid (n s), ∀ g ∈ grid,
      n s * points.countP (wide u g) ≤ points.length * (params s points.length).L)
    (mass : ∀ u ∈ Shells.grid (n s), ∀ g ∈ grid,
      (points.map (fun x => (signal (params s points.length) hit wide u g x).abs)).sum ≤
        (params s points.length).K)
    (osc : ∀ u ∈ Shells.grid (n s), ∀ v ∈ Shells.grid (n s), ∀ g ∈ grid, ∀ h ∈ grid,
      oscillation points (signal (params s points.length) hit wide u g)
        (fun x (_ : Unit) => wide v h x) () ≤ (points.length:Rat) / ((T s:Rat)^488 * dist u v))
    (correl : ∀ u ∈ Shells.grid (n s), ∀ v ∈ Shells.grid (n s), ∀ g ∈ grid, ∀ h ∈ grid,
      weighted points (signal (params s points.length) hit wide u g)
        (signal (params s points.length) hit wide v h) ≤
          (points.length:Rat) / ((T s:Rat)^488 * dist u v ^ 2)) :
    LocalData (params s points.length) points (Shells.grid (n s)) grid (n s) 1 (B s) hit wide
      (cost s) ((T s : Rat)^300) := by
  have hl := List.length_pos_iff.mpr hne
  have hg : Shells.grid (n s) ≠ [] := List.ne_nil_of_length_pos (by
    rw [grid_length]
    exact Nat.mul_pos (n_pos s) (n_pos s))
  refine ⟨hg,Scale.valid s hl,Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s)),
    fun u _ v _ => Rat.le_of_lt (cost_pos s u v),cost_budget s,
    ⟨nested,average,mass,?_,Scale.budget s hl⟩,
    geometry (s:=s) points grid _ hl correl⟩
  intro u hu v hv g hg j hj
  exact osc_cost hl (osc_nonneg _ _ _) (osc u hu v hv g hg j hj)

end Plank.Rows
