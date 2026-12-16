module
public import Plank.Direction
import all Plank.Direction
public import Plank.Sampling

/-!
# The count for one fixed test

The sampling argument uses sums over a finite list of points. The direction
estimate uses normalized averages over this list. We convert between them,
including the threshold, and clear the denominator of the probability bound.
-/

@[expose] public section

namespace Plank.SingleTest

open Plank.Direction Plank.Sampling

variable {X : Type u} {U : Type v} {G : Type w}

/-- Geometric data independent of the bounded test H. The constant q
normalizes point sums, C bounds the correlations uniformly over both shifts,
and K bounds the average of each row of C. The last inequality is the
numerical condition for the desired count ratio A/B. -/
structure Geometry (points : List X) (us : List U) (grid : List G)
    (d : U → G → X → Rat) (a : Rat) (A B : Nat) : Prop where
  nonneg : 0 ≤ a
  estimates : ∃ (q K : Rat) (C : U → U → Rat),
    0 < q ∧ q * (points.length : Rat) = 1 ∧ 0 < q * a ∧ 0 ≤ K ∧
    (∀ u ∈ us, ∀ v ∈ us, 0 ≤ C u v) ∧
    (∀ u ∈ us, ∀ v ∈ us, ∀ g ∈ grid, ∀ h ∈ grid,
      q * weighted points (d u g) (d v h) ≤ C u v) ∧
    (∀ u ∈ us, total us (C u) ≤ (us.length : Rat) * K) ∧
    (B : Rat) * K ≤ (A : Rat) * (q * a) * (q * a)

variable {points : List X} {us : List U} {grid : List G} {d : U → G → X → Rat}
  {a : Rat} {A B : Nat}

theorem pair_ofList {q : Rat} (hq : 0 ≤ q) (hn : q * (points.length : Rat) = 1)
    (f g : X → Rat) :
    (Mean.ofList points q hq hn).pair f g = q * weighted points f g := by
  rfl

private theorem normalized_count (H : X → Rat) {q : Rat}
    (hq : 0 < q) (hn : q * (points.length : Rat) = 1) :
    (detected (Mean.ofList points q (Std.le_of_lt hq) hn) us grid d H (q * a)).length =
    us.countP (fun u => grid.any fun g => decide (a ≤ weighted points (d u g) H)) := by
  have cancel (b : Rat) : q * a ≤ q * b ↔ a ≤ b :=
    ⟨fun h => Rat.le_of_mul_le_mul_left h hq,
     fun h => Rat.mul_le_mul_of_nonneg_left h (Std.le_of_lt hq)⟩
  unfold detected
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro u _
  simp only [List.any_eq_true, decide_eq_true_eq, pair_ofList, cancel]

private theorem clear_bound {m n : Nat} {δ K : Rat} (hp : 0 < δ)
    (h : (m : Rat) * (δ * δ) ≤ (n : Rat) * K)
    (hnum : (B : Rat) * K ≤ (A : Rat) * δ * δ) :
    B * m ≤ A * n := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_mul]
  apply Rat.le_of_mul_le_mul_right (c := δ * δ) _ (Rat.mul_pos hp hp)
  have h₁ := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := B))
  have h₂ := Rat.mul_le_mul_of_nonneg_left hnum (Rat.natCast_nonneg (a := n))
  grind

/-- The count needed on one fiber after the sampled data have fixed H.
The shift is allowed to depend on the direction. -/
theorem count_bound (geom : Geometry points us grid d a A B)
    (H : X → Rat) (hH : ∀ x, (H x).abs ≤ 1) :
    B * us.countP (fun u => grid.any fun g => decide (a ≤ weighted points (d u g) H)) ≤
    A * us.length := by
  obtain ⟨ha, q, K, C, hq, hn, hp, hK, hC, hpair, hrow, hnum⟩ := geom
  have hb (x : X) : -1 ≤ H x ∧ H x ≤ 1 := by
    have h := hH x
    rcases Rat.le_total (a := 0) (b := H x) with h₀ | h₀
    · rw [Rat.abs_of_nonneg h₀] at h
      grind
    · rw [Rat.abs_of_nonpos h₀] at h
      grind
  have h := grid_bound (Mean.ofList points q (Std.le_of_lt hq) hn) us grid d H C
    (Rat.mul_nonneg (Std.le_of_lt hq) ha) hK hb hC
    (fun u hu v hv g hg b hb' => by
      rw [pair_ofList]
      exact hpair u hu v hv g hg b hb') hrow
  rw [normalized_count H hq hn] at h
  exact clear_bound hp h hnum

end Plank.SingleTest
