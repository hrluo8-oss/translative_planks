module
public import Plank.FullCells

/-!
# Finite and positive volume

Every admissible family is a subfamily of the products of full cells.
Conversely, taking all such products at a sufficiently fine mesh gives
a positive lower bound on the volume of the domain.
-/

public section
namespace Plank.Annulus
variable {d n : ℕ}

theorem contents_bdd {S : Set (Fin n → Fin d → ℝ)} (hsub : S ⊆ domain d n) :
    BddAbove (contents S) := by
  refine ⟨(3:ℝ)^(d*n), ?_⟩
  rintro b ⟨M, L, hM, hL, hinside, rfl⟩
  have h : L ⊆ Product.draws (full d M) n := by
    intro z hz
    exact (mem_full hM z).mpr (fun y hy => hsub (hinside z hz y hy))
  have hlen := hL.length_le_of_subset h
  rw [Product.draws_length] at hlen
  have hbound : L.length ≤ (3*M)^(d*n) := by
    rw [Nat.pow_mul]
    exact hlen.trans (Nat.pow_le_pow_left ((full_upper d M).trans
      (Nat.pow_le_pow_left (show 2*M+1 ≤ 3*M by omega) d)) n)
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hM) _), ← mul_pow]
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
    (Nat.cast_le (α:=ℝ)).mpr hbound

theorem domain_pos (hd : 3 ≤ d) : 0 < vol (domain d n) := by
  obtain ⟨A,M,_,hM,hcount⟩ := full_count d hd
  have hfull : 0 < (full d M).length := by
    have h := hcount M le_rfl
    have hp : 0 < (2*M+1)^d := Nat.pow_pos (by omega)
    by_contra hzero
    rw [show (full d M).length = 0 by omega, Nat.mul_zero] at h
    omega
  let L := Product.draws (full d M) n
  have hL : 0 < L.length := by
    rw [Product.draws_length]
    exact Nat.pow_pos hfull
  have hmem : (L.length : ℝ) / (M : ℝ)^(d*n) ∈ contents (domain d n) :=
    ⟨M, L, hM, draws_nodup (full_nodup d M) n, fun z hz => (mem_full hM z).mp hz, rfl⟩
  exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hL) (pow_pos (Nat.cast_pos.mpr hM) _))
    (le_csSup (contents_bdd (Set.Subset.refl _)) hmem)

end Plank.Annulus
