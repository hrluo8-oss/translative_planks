module
public import Plank.Angles
public import Plank.Annulus
public import Plank.Slice
public import Plank.TwoFibers
import all Plank.Shift

/-!
# Counting directions in a cap

Use a largest coordinate, with its sign, to normalize a nonzero lattice
vector. If the center of a cap has coordinate p equal to 1, fixing the
p-th lattice coordinate restricts every other coordinate to a short
interval. Applying this to two coordinates gives a quadratic cap bound.
-/

@[expose] public section
namespace Plank.Atlas
open Annulus Product
variable {d M N A : Nat}

/-- Retain the sign of a largest entry in absolute value. -/
def largest : List Int → Int
  | [] => 0
  | x :: xs =>
    let y := largest xs
    if y.natAbs ≤ x.natAbs then x else y

private theorem largest_spec (xs : List Int) :
    (∀ x ∈ xs, x.natAbs ≤ (largest xs).natAbs) ∧
    (largest xs = 0 ∨ largest xs ∈ xs) := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih =>
    simp only [largest, List.mem_cons]
    split <;> grind

def den (z : Fin d → Int) : Int := largest ((List.finRange d).map z)

/-- The largest absolute coordinate is normalized to 1. -/
def direction (z : Fin d → Int) (i : Fin d) : Rat := (z i : Rat) / (den z : Rat)

private theorem den_max (z : Fin d → Int) (i : Fin d) :
    (z i).natAbs ≤ (den z).natAbs :=
  (largest_spec _).1 _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)

private theorem den_spec (hM : 0 < M) {z : Fin d → Int} (hz : z ∈ shell d M) :
    0 < (den z).natAbs ∧ (den z).natAbs ≤ M ∧ ∃ i, z i = den z := by
  obtain ⟨hm, hl, _⟩ := mem_shell.mp hz
  have hn : den z ≠ 0 := by
    intro h
    have he (i : Fin d) : z i = 0 := by
      have hi := den_max z i
      rw [h] at hi
      omega
    have hs (xs : List (Fin d)) : (xs.map fun i => z i * z i).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih => rw [List.map_cons, List.sum_cons, he i, ih]; decide
    rw [hs, Int.mul_zero] at hl
    have hp : 0 < (M : Int) := by omega
    rw [Int.pow_succ, Int.pow_one] at hl
    have := Int.mul_pos hp hp
    omega
  have hmem := (largest_spec ((List.finRange d).map z)).2.resolve_left hn
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hmem
  change z i = den z at hi
  have hb := mem_axis.mp (hm i)
  exact ⟨by omega, by omega, i, hi⟩

private theorem abs_cast (z : Int) : (z : Rat).abs = (z.natAbs : Rat) := by
  rw [← Rat.intCast_natCast]
  by_cases hz : 0 ≤ z
  · rw [Int.natAbs_of_nonneg hz, Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr hz)]
  · have h : z ≤ 0 := by omega
    rw [Int.ofNat_natAbs_of_nonpos h, Rat.intCast_neg, Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr h)]

private theorem den_ne {z : Fin d → Int} (h : 0 < (den z).natAbs) : (den z : Rat) ≠ 0 := by
  intro he
  have hh := Rat.natCast_pos.mpr h
  rw [← abs_cast, he] at hh
  exact (by decide : ¬ (0:Rat) < (0:Rat).abs) hh

private theorem den_mul {z : Fin d → Int} (h : 0 < (den z).natAbs) (i : Fin d) :
    (z i : Rat) = (den z : Rat) * direction z i := by
  rw [direction, Rat.mul_comm, Rat.div_mul_cancel (den_ne h)]

theorem direction_den (hM : 0 < M) {z : Fin d → Int} (hz : z ∈ shell d M) :
    ∃ c : Int, 0 < c.natAbs ∧ c.natAbs ≤ M ∧ ∀ i, (z i : Rat) = (c : Rat) * direction z i := by
  obtain ⟨hp, hb, _⟩ := den_spec hM hz
  exact ⟨den z, hp, hb, den_mul hp⟩

theorem direction_good (hM : 0 < M) {z : Fin d → Int} (hz : z ∈ shell d M) :
    Good (direction z) := by
  obtain ⟨hp, _, i, hi⟩ := den_spec hM hz
  constructor
  · intro j
    have he := congrArg Rat.abs (den_mul hp j)
    rw [Shift.abs_mul, abs_cast, abs_cast] at he
    have hd : (direction z j).abs ≤ 1 := by
      apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
      rw [← he, Rat.mul_one]
      exact Rat.natCast_le_natCast.mpr (den_max z j)
    rcases Rat.le_total (a:=0) (b:=direction z j) with h | h
    · rw [Rat.abs_of_nonneg h] at hd; grind
    · rw [Rat.abs_of_nonpos h] at hd; grind
  · refine ⟨i, ?_⟩
    have he := den_mul hp i
    rw [hi] at he
    have hn := den_ne hp
    grind

private def column (M N : Nat) (r a : Rat) (y x : Int) : Bool :=
  decide (4 * (N:Rat) * ((x:Rat) - a * (y:Rat)).abs ≤ (M:Rat) * r)

private theorem inside_column {r : Rat} (hM : 0 < M) (hr : 1 ≤ r)
    {z : Fin d → Int} (hz : z ∈ shell d M) {u : Fin d → Rat}
    (hc : dist N u (direction z) ≤ r) {p : Fin d} (hp : u p = 1) (j : Fin d) :
    column M N r (u j) (z p) (z j) = true := by
  obtain ⟨c, _, hb, he⟩ := direction_den hM hz
  have h := Rat.le_trans (minor_le N u (direction z) p j) hc
  rw [hp, Rat.one_mul] at h
  have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=c.natAbs))
  have hb' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hb)
    (show 0 ≤ r by grind)
  have hf : (z j:Rat) - u j * (z p:Rat) =
      (c:Rat) * (direction z j - u j * direction z p) := by
    rw [he j, he p]
    grind
  unfold column
  apply decide_eq_true
  rw [hf, Shift.abs_mul, abs_cast]
  grind

private theorem col_count {r : Rat} (hN : 0 < N) (hNM : N ≤ M) (hr : 1 ≤ r)
    (a : Rat) (y : Int) :
    ((axis M).countP (column M N r a y) : Rat) * N ≤ ((axis M).length : Rat) * (2*r) := by
  have hn := Rat.natCast_pos.mpr hN
  have hnm := Rat.natCast_le_natCast.mpr hNM
  have hm := Rat.mul_le_mul_of_nonneg_left hr (Rat.natCast_nonneg (a:=M))
  have h0 : 0 ≤ (M:Rat) * r := by grind
  have hq : 0 ≤ (M:Rat) * r / N := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.inv_pos.mpr hn))
  have both (x : Rat) : x ≤ x.abs ∧ -x ≤ x.abs := by
    rcases Rat.le_total (a:=0) (b:=x) with h | h
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos h]; grind
  rw [List.countP_eq_length_filter]
  have hlen : (((axis M).filter (column M N r a y)).length : Rat) ≤
      1 + (M:Rat) * r / N := by
    apply Slice.length_le_of_diameter (List.filter_sublist.nodup (axis_nodup _)) hq
    intro i hi j hj _
    have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
    have hj' := of_decide_eq_true (List.mem_filter.mp hj).2
    have hp : 0 ≤ 4 * (N:Rat) := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left (both ((i:Rat) - a * (y:Rat))).1 hp
    have h2 := Rat.mul_le_mul_of_nonneg_left (both ((j:Rat) - a * (y:Rat))).2 hp
    apply Rat.le_of_mul_le_mul_right _ hn
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hn)]
    grind
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hlen (Rat.le_of_lt hn))
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hn), axis_length,
    Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  grind

private theorem other_two (hd : 3 ≤ d) (p : Fin d) :
    ∃ j k : Fin d, j ≠ p ∧ k ≠ p ∧ k ≠ j := by
  have choose (i l : Nat) (hi : i < d) (hl : l < d)
      (h1 : i ≠ p.val) (h2 : l ≠ p.val) (h3 : l ≠ i) :
      ∃ j k : Fin d, j ≠ p ∧ k ≠ p ∧ k ≠ j :=
    ⟨⟨i, hi⟩, ⟨l, hl⟩, fun e => h1 (congrArg Fin.val e),
      fun e => h2 (congrArg Fin.val e), fun e => h3 (congrArg Fin.val e)⟩
  by_cases h0 : p.val = 0
  · apply choose 1 2 <;> omega
  by_cases h1 : p.val = 1
  · apply choose 0 2 <;> omega
  apply choose 0 1 <;> omega

/-- Count cap hits with their multiplicities. The subset may be chosen
arbitrarily, provided it occupies at least a 1/A fraction of the cube. -/
theorem lattice_cap (hd : 3 ≤ d) (hN : 0 < N) (hNM : N ≤ M)
    (xs : List (Fin d → Int)) (hxs : xs.Sublist (shell d M))
    (hA : (2*M+1)^d ≤ A * xs.length) (u : Fin d → Rat) (hu : Good u)
    (r : Rat) (hr : 1 ≤ r) :
    (((xs.map direction).countP (fun v => decide (dist N u v ≤ r))) : Rat) * (N:Rat) * N ≤
      ((xs.map direction).length : Rat) * ((A:Rat)*4) * r^2 := by
  obtain ⟨p, hp⟩ := hu.2
  obtain ⟨j, k, hjp, hkp, hkj⟩ := other_two hd p
  let f := column M N r (u j)
  let g := column M N r (u k)
  let test (z : Fin d → Int) := f (z p) (z j) && g (z p) (z k)
  have hM : 0 < M := Nat.lt_of_lt_of_le hN hNM
  have he : (xs.map direction).countP (fun v => decide (dist N u v ≤ r)) ≤
      (draws (axis M) d).countP test := by
    rw [List.countP_map]
    apply Nat.le_trans (m := xs.countP test)
    · apply List.countP_mono_left
      intro z hz h
      have hc : dist N u (direction z) ≤ r := of_decide_eq_true h
      have hz' := hxs.subset hz
      exact Bool.and_eq_true_iff.mpr
        ⟨inside_column hM hr hz' hc hp j, inside_column hM hr hz' hc hp k⟩
    · rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      exact ((hxs.trans (shell_sublist d M)).filter test).length_le
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr he)
    (Rat.natCast_nonneg (a:=N))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h Rat.natCast_nonneg)
  apply Rat.le_trans (two_fibers (N:=N) (axis M) p j k hjp hkp hkj f g (2*r)
    (by grind) (col_count hN hNM hr (u j)) (col_count hN hNM hr (u k)))
  rw [draws_length, axis_length, List.length_map]
  have ha := Rat.natCast_le_natCast.mpr hA
  rw [Rat.natCast_mul] at ha
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha
    (Rat.pow_nonneg (n:=2) (show 0 ≤ 2*r by grind)))
  exact Std.le_of_eq (by grind)

end Plank.Atlas
