module
public import Std

/-!
# Greedy deletion

A list without repetitions represents a finite set of indices in a fixed order.
All the sets constructed below are sublists, so their order is inherited.
For a cost function Ψ, deleting i from S changes the cost by Ψ (S.erase i) - Ψ S.
Only an upper bound on this change is needed.
-/

public section

namespace Plank.Deletion

open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {ι : Type u} [BEq ι] [LawfulBEq ι]
variable {R : Type v} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Delete an index whenever the increase in cost is strictly below τ.
The potential is the cost plus τ per surviving index. -/
theorem greedy (Ψ : List ι → R) (τ : R) (full : List ι) :
    ∃ S : List ι, S.Sublist full ∧
      Ψ S + (S.length : R) * τ ≤ Ψ full + (full.length : R) * τ ∧
      ∀ i ∈ S, τ ≤ Ψ (S.erase i) - Ψ S := by
  by_cases h : ∃ i ∈ full, Ψ (full.erase i) - Ψ full < τ
  · obtain ⟨i, hi, hlow⟩ := h
    have hlen : full.length = (full.erase i).length + 1 := by
      have hp := List.length_pos_of_mem hi
      rw [List.length_erase_of_mem hi]
      omega
    obtain ⟨S, hS, hcost, hstop⟩ := greedy Ψ τ (full.erase i)
    refine ⟨S, hS.trans List.erase_sublist, Std.le_trans hcost ?_, hstop⟩
    rw [hlen, Semiring.natCast_succ]
    grind
  · refine ⟨full, .refl _, Std.le_refl _, ?_⟩
    exact fun i hi => Std.not_lt.mp (fun hlow => h ⟨i, hi, hlow⟩)
termination_by full.length
decreasing_by omega

/-- Telescoping the cost along head deletions bounds the gap to the empty list. -/
theorem empty_sub_le (Ψ : List ι → R) {full : List ι} {K : R}
    (hK : ∀ T : List ι, T.Sublist full → ∀ i ∈ T, Ψ (T.erase i) - Ψ T ≤ K)
    {S : List ι} (hS : S.Sublist full) :
    Ψ [] - Ψ S ≤ K * (S.length : R) := by
  induction S with
  | nil =>
    rw [List.length_nil, Semiring.natCast_zero]
    grind
  | cons i T ih =>
    have htail : T.Sublist full := ((List.Sublist.refl T).cons i).trans hS
    have hrest := ih htail
    have hstep := hK _ hS i List.mem_cons_self
    rw [List.erase_cons_head] at hstep
    rw [List.length_cons, Semiring.natCast_succ]
    grind

/-- A gap at the full list forces a large sublist in which every deletion costs
at least τ. The surviving list also retains the original gap minus at most
τ times the initial number of indices. -/
theorem exists_large_sublist (Ψ : List ι → R) {full : List ι} (hfull : full.Nodup)
    {K τ gap : R} (hτ : 0 ≤ τ)
    (hK : ∀ T : List ι, T.Sublist full → ∀ i ∈ T, Ψ (T.erase i) - Ψ T ≤ K)
    (hgap : gap < Ψ [] - Ψ full) :
    ∃ S : List ι, S.Sublist full ∧ S.Nodup ∧
      gap - (full.length : R) * τ < Ψ [] - Ψ S ∧
      gap - (full.length : R) * τ < K * (S.length : R) ∧
      ∀ i ∈ S, τ ≤ Ψ (S.erase i) - Ψ S := by
  obtain ⟨S, hS, hcost, hstop⟩ := greedy Ψ τ full
  have hnonneg : 0 ≤ (S.length : R) * τ :=
    OrderedRing.mul_nonneg OrderedRing.natCast_nonneg hτ
  have hleft : gap - (full.length : R) * τ < Ψ [] - Ψ S := by grind
  exact ⟨S, hS, hS.nodup hfull, hleft,
    Std.lt_of_lt_of_le hleft (empty_sub_le Ψ hK hS), hstop⟩

end Plank.Deletion
