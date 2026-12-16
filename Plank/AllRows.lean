module
public import Plank.Strong
import all Plank.Strong
import all Plank.Many
import all Plank.Moments
import all Plank.MomentBounds
import all Plank.PairBound
import all Plank.Rows
import all Plank.Assemble

/-!
# Random directions from an arbitrary finite list

The argument only needs a bound on each row of the inverse square
distance matrix. Repetitions are allowed. The row bound is expressed
as an average so that repeating the whole list has no effect.
-/
@[expose] public section
namespace Plank
open Sampling Scale
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096

variable {X D G : Type}

namespace AllRows

private noncomputable def cost (s : Nat) (dist : D → D → Rat) (u v : D) : Rat :=
  (T s:Rat)^224 / dist u v ^ 2

private noncomputable def corr (s : Nat) (dist : D → D → Rat) (u v : D) : Rat :=
  (1 / (T s:Rat)^488) / dist u v ^ 2

private def row (s : Nat) (us : List D) (dist : D → D → Rat) : Prop :=
  ∀ u ∈ us, (us.map (fun v => 1 / dist u v ^ 2)).sum ≤
    (us.length:Rat) * (T s:Rat)^2 / ((n s:Rat) * (n s:Rat))

variable {s : Nat} {us : List D} {dist : D → D → Rat}

private theorem dist_pos (hd : ∀ u v, 1 ≤ dist u v) (u v : D) : 0 < dist u v := by
  have := hd u v
  grind

private theorem scale_row (hrow : row s us dist) {u : D} (hu : u ∈ us)
    {w : Rat} (hw : 0 ≤ w) :
    (us.map (fun v => w / dist u v ^ 2)).sum ≤
      w * ((us.length:Rat) * (T s:Rat)^2 / ((n s:Rat) * (n s:Rat))) := by
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (hrow u hu) hw)
  rw [← PairBound.sum_scale']
  apply Std.le_of_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]

private theorem strong_row (hrow : row s us dist) (u : D) (hu : u ∈ us) :
    (us.map (cost s dist u)).sum ≤ Rows.p s * us.length := by
  apply Rat.le_trans (scale_row hrow hu
    (Rat.pow_nonneg (n := 224) (Rat.natCast_nonneg (a := T s))))
  have hn := Rat.natCast_pos.mpr (n_pos s)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hn hn)
  rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hn hn)),
    Rat.mul_comm (Rows.p s), Rat.mul_assoc (us.length:Rat), Rows.p_cancel,
    Rat.mul_comm (us.length:Rat), ← Rat.mul_assoc, ← Lean.Grind.Semiring.pow_add,
    Rat.mul_comm]
  exact Rat.le_refl

private theorem cost_budget (hrow : row s us dist) (u : D) (hu : u ∈ us) :
    2 * (n s:Rat) * (n s:Rat) * (us.map (cost s dist u)).sum ≤
      (T s:Rat)^300 * (us.length : Rat) := by
  have hp : 2 * (n s:Rat) * (n s:Rat) * Rows.p s ≤ (T s:Rat)^300 := by
    rw [Rat.mul_assoc 2, Rat.mul_assoc 2, Rat.mul_comm _ (Rows.p s), Rows.p_cancel]
    have ht : (2:Rat) ≤ (T s : Rat) := by
      have h := T_large s
      exact Rat.natCast_le_natCast.mpr (show 2 ≤ T s by omega)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ht (Rat.pow_nonneg Rat.natCast_nonneg))
    rw [Rat.mul_comm, ← Rat.pow_succ]
    exact Rows.pow_mono (by decide)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (strong_row hrow u hu)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg))
  rw [← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right hp Rat.natCast_nonneg

private theorem corr_budget (hrow : row s us dist) (u : D) (hu : u ∈ us) :
    (us.map (corr s dist u)).sum ≤ (us.length:Rat) * (1 / (T s:Rat)^1320) := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hn := Rat.natCast_pos.mpr (n_pos s)
  have hw : 0 < 1 / (T s:Rat)^488 := Rows.div_pos (by decide) (Rat.pow_pos ht)
  apply Rat.le_trans (scale_row hrow hu (Rat.le_of_lt hw))
  apply Rows.clear_corr (Rat.pow_pos ht) (Rat.pow_pos ht)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hn hn)
  rw [Rat.mul_assoc, Rat.mul_comm ((T s:Rat)^1320), ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hn hn)),
    Rat.mul_assoc, Rat.mul_assoc (us.length:Rat) ((T s:Rat)^488)]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  rw [n, Rat.natCast_pow]
  simp only [← Lean.Grind.Semiring.pow_add]
  exact Rows.pow_mono (by decide)

private theorem osc_cost {x : Rat} {u v : D} {size : Nat}
    (hm : 0 < size) (hd : ∀ u v, 1 ≤ dist u v) (hx : 0 ≤ x)
    (h : x ≤ (size:Rat)/((T s:Rat)^488 * dist u v)) :
    x^2 / (params s size).t^2 ≤ cost s dist u v := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hc := Rows.scaled_osc hx (Rat.pow_pos (n:=488) ht) (Rat.pow_pos (n:=112) ht)
    (Rat.natCast_pos.mpr hm) (dist_pos hd u v) h
  have he : ((T s:Rat)^112)^2 = (T s:Rat)^224 := by
    rw [show ∀ z:Rat, z^2=z*z by intro z; grind, ← Lean.Grind.Semiring.pow_add]
  rw [he, ← Lean.Grind.Semiring.pow_add] at hc
  exact hc

private theorem geometry (points : List X) (off : List G) (d : D → G → X → Rat)
    (hl : 0 < points.length) (hd : ∀ u v, 1 ≤ dist u v) (hrow : row s us dist)
    (h : ∀ u ∈ us, ∀ v ∈ us, ∀ g ∈ off, ∀ j ∈ off,
        weighted points (d u g) (d v j) ≤ (points.length:Rat) / ((T s:Rat)^488 * dist u v ^ 2)) :
    SingleTest.Geometry points us off d (params s points.length).a 1 (B s) := by
  have hm := Rat.natCast_pos.mpr hl
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hp : 0 < (params s points.length).a := Rows.div_pos hm (Rat.pow_pos ht)
  have hq : 0 < 1/(points.length:Rat) := Rows.div_pos (by decide) hm
  have hc (u v : D) : 0 < corr s dist u v :=
    Rows.div_pos (Rows.div_pos (by decide) (Rat.pow_pos ht)) (Rat.pow_pos (dist_pos hd u v))
  refine ⟨Rat.le_of_lt hp,1/(points.length:Rat),1/(T s:Rat)^1320,corr s dist,hq,
    Rat.div_mul_cancel (Rat.ne_of_gt hm),Rat.mul_pos hq hp,
    Rat.le_of_lt (Rows.div_pos (by decide) (Rat.pow_pos ht)),
    fun u _ v _ => Rat.le_of_lt (hc u v),?_,corr_budget hrow,?_⟩
  · intro u hu v hv g hg j hj
    exact Rows.normalize_bound hm (Rat.pow_pos ht) (Rat.pow_pos (dist_pos hd u v))
      (h u hu v hv g hg j hj)
  · simp only [params,Rows.normalized hm,B,Rat.natCast_pow,Rat.natCast_ofNat]
    have ht' := Rows.threshold (Rat.pow_pos (n:=120) ht) (Rat.pow_pos (n:=600) ht)
    simp only [← Lean.Grind.Semiring.pow_add] at ht'
    exact ht'

private theorem cost_nonneg (s : Nat) (hd : ∀ u v, 1 ≤ dist u v) (u v : D) :
    0 ≤ cost s dist u v :=
  Rat.le_of_lt (Rows.div_pos (Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s)))
    (Rat.pow_pos (dist_pos hd u v)))

private theorem cost_upper (s : Nat) (hd : ∀ u v, 1 ≤ dist u v) (u v : D) :
    cost s dist u v ≤ (T s:Rat)^224 := by
  have hd2 : 1 ≤ dist u v ^ 2 := by
    have h := Rows.square_le (by decide) (hd u v)
    simpa only [show (1:Rat)^2 = 1 by decide] using h
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 2) (dist_pos hd u v))
  rw [cost, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (dist_pos hd u v)))]
  have h := Rat.mul_le_mul_of_nonneg_left hd2
    (Rat.pow_nonneg (n := 224) (Rat.natCast_nonneg (a := T s)))
  rwa [Rat.mul_one] at h

open Product PairBound

private theorem exceptional_pairs (hus : us ≠ []) (hsym : ∀ u v, dist u v = dist v u)
    (hd : ∀ u v, 1 ≤ dist u v) (hrow : row s us dist) :
    2 * (n s)^2 * (draws us (n s)).countP (pairBad (cost s dist) ((T s:Rat)^300)) ≤
      (draws us (n s)).length := by
  have ht := Rat.natCast_pos.mpr (T_pos s)
  have hc := cost_nonneg s hd
  have he (u v : D) : cost s dist u v = cost s dist v u := by unfold cost; rw [hsym u v]
  have hm := moment16 us (cost s dist) hus (Rows.strong_p_nonneg s)
    (Rat.pow_nonneg (n := 224) (Rat.le_of_lt ht)) (Rat.pow_nonneg (n := 227) (Rat.le_of_lt ht))
    (strong_row hrow) he (cost_upper s hd) hc (Rows.strong_budget s)
  refine tail_count _ (pairSum (cost s dist)) (e := (T s:Rat)^300) (2 * (n s)^2) ?_
    (Rat.pow_nonneg (Rat.le_of_lt ht)) (Rat.pow_pos ht) hm ?_
  · intro x
    unfold pairSum
    exact sum_nonneg _ _ (fun i _ => sum_nonneg _ _ (fun j _ => hc (x i) (x j)))
  · rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    exact Rows.tail_budget s

end AllRows

/-- Arbitrary independent samples from a finite list. A single exceptional
set works for every placement, even when chosen after seeing the sample. -/
theorem many_all_rows (s : Nat) (points : List X) (us : List D) (dist : D → D → Rat)
    (hit wide : D → Slot (n s) → X → Bool) (hus : us ≠ [])
    (hsym : ∀ u v, dist u v = dist v u) (hd : ∀ u v, 1 ≤ dist u v)
    (hrow : ∀ u ∈ us, (us.map (fun v => 1 / dist u v ^ 2)).sum ≤
      (us.length:Rat) * (T s:Rat)^2 / ((n s:Rat) * (n s:Rat)))
    (hne : points ≠ [])
    (nested : ∀ u ∈ us, ∀ g ∈ List.finRange (n s + n s + 1), ∀ x,
      hit u g x = true → wide u g x = true)
    (average : ∀ u ∈ us, ∀ g ∈ List.finRange (n s + n s + 1),
      n s * points.countP (wide u g) ≤ points.length * (params s points.length).L)
    (mass : ∀ u ∈ us, ∀ g ∈ List.finRange (n s + n s + 1),
      (points.map (fun x => (signal (params s points.length) hit wide u g x).abs)).sum ≤
        (params s points.length).K)
    (osc : ∀ u ∈ us, ∀ v ∈ us, ∀ g ∈ List.finRange (n s + n s + 1),
      ∀ h ∈ List.finRange (n s + n s + 1),
      oscillation points (signal (params s points.length) hit wide u g)
        (fun x (_ : Unit) => wide v h x) () ≤ (points.length:Rat) / ((T s:Rat)^488 * dist u v))
    (correl : ∀ u ∈ us, ∀ v ∈ us, ∀ g ∈ List.finRange (n s + n s + 1),
      ∀ h ∈ List.finRange (n s + n s + 1),
      weighted points (signal (params s points.length) hit wide u g)
        (signal (params s points.length) hit wide v h) ≤
          (points.length:Rat) / ((T s:Rat)^488 * dist u v ^ 2)) :
    ∃ bad : (Fin (n s) → D) → Bool,
      (n s)^2 * (Product.draws us (n s)).countP bad ≤ (Product.draws us (n s)).length ∧
      ∀ ω ∈ Product.draws us (n s), bad ω = false →
        ∀ j : Fin (n s) → Slot (n s), ∃ x ∈ points, ∀ i, hit (ω i) (j i) x = false := by
  have hl := List.length_pos_iff.mpr hne
  have hr : AllRows.row s us dist := hrow
  have h : LocalData (params s points.length) points us (List.finRange (n s + n s + 1))
      (n s) 1 (B s) hit wide (AllRows.cost s dist) ((T s:Rat)^300) := by
    refine ⟨hus,Scale.valid s hl,Rat.pow_pos (Rat.natCast_pos.mpr (T_pos s)),
      fun u _ v _ => AllRows.cost_nonneg s hd u v,AllRows.cost_budget hr,
      ⟨nested,average,mass,?_,Scale.budget s hl⟩,
      AllRows.geometry points _ _ hl hd hr correl⟩
    intro u hu v hv g hg j hj
    exact AllRows.osc_cost hl hd (Rows.osc_nonneg _ _ _) (osc u hu v hv g hg j hj)
  obtain ⟨bad,hbad,ok⟩ := many_finite h (Nat.pow_pos (T_pos s))
    (AllRows.exceptional_pairs hus hsym hd hr) (by
      rw [List.length_finRange]
      exact Scale.counting_strong s points.length)
  exact ⟨bad,hbad,fun ω hω hb j => ok ω hω hb j (fun i => List.mem_finRange _)⟩

end Plank

