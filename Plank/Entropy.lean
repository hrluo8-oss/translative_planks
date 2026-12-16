module
public import Plank.Finite
public import Plank.Binomial
public import Plank.Growth

/-!
# A bound on the total cost of the witnesses

Weight every term by the common factor (2M)^n 4^minTests. For a witness
with ℓ tests, the factor 4^minTests costs at most 4^ℓ and the code costs
at most L^ℓ. The one-test bound absorbs both factors and another (2M)^ℓ.
Summing the remaining binomial terms gives (2M + 1)^n.
-/
@[expose] public section
namespace Plank

open UnionBound

private theorem scaled_sum {xs ys : List Nat} {f g : Nat → Nat} {q r : Nat}
    (hs : xs.Sublist ys) (h : ∀ ℓ ∈ xs, q * f ℓ ≤ g ℓ * r) :
    q * (xs.map f).sum ≤ (ys.map g).sum * r := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem codes_pow_le {n gridSize L : Nat}
    (hL : 1 + 2*n*gridSize ≤ L^10) (ℓ : Nat) :
    (1 + 2*n*gridSize)^(ℓ/10) ≤ L^ℓ := by
  have hpos : 0 < L := by
    cases L with
    | zero => simp at hL
    | succ => omega
  calc
    _ ≤ (L^10)^(ℓ/10) := Nat.pow_le_pow_left hL _
    _ = L^(10*(ℓ/10)) := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)

private theorem scaled_term {n gridSize minTests A B M L ℓ : Nat}
    (hL : 1 + 2*n*gridSize ≤ L^10) (hAB : 8*M*L*A ≤ B)
    (hmin : minTests ≤ ℓ) (hmax : ℓ ≤ n) :
    (2*M)^n * 4^minTests * (chooseCount n ℓ * (1 + 2*n*gridSize)^(ℓ/10) * cost A B n ℓ) ≤
      chooseCount n ℓ * (2*M)^(n-ℓ) * B^n := by
  have hsingle : 4 * (2*M) * L * A ≤ B := by
    rw [← Nat.mul_assoc 4 2 M]
    exact hAB
  have hcharge : 4^minTests * (2*M)^ℓ * (1 + 2*n*gridSize)^(ℓ/10) * A^ℓ ≤ B^ℓ := by
    have hpower := Nat.pow_le_pow_left hsingle ℓ
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpower
    exact Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) hmin))
        (codes_pow_le hL ℓ))) hpower
  have split (d : Nat) : d^n = d^(n-ℓ) * d^ℓ := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hmax]
  calc
    _ = chooseCount n ℓ * (2*M)^(n-ℓ) *
        (B^(n-ℓ) * (4^minTests * (2*M)^ℓ * (1 + 2*n*gridSize)^(ℓ/10) * A^ℓ)) := by
      rw [cost, split (2*M)]
      ac_rfl
    _ ≤ chooseCount n ℓ * (2*M)^(n-ℓ) * (B^(n-ℓ) * B^ℓ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcharge)
    _ = _ := by rw [← split B]

private theorem cancel_scale {k d w b : Nat} (hk : 2 ≤ k) (hd : 0 < d) (hb : 0 < b)
    (h : d * 4^k * w ≤ 2^k * d * b) : 2 * w < b := by
  have hstrict : 2 * 2^k < 4^k := by
    rw [Nat.mul_comm, ← Nat.pow_succ, show 4 = 2^2 from rfl, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := d * 4^k)
  calc
    _ = 2 * (d * 4^k * w) := by ac_rfl
    _ ≤ 2 * (2^k * d * b) := Nat.mul_le_mul_left _ h
    _ = (2 * 2^k) * (d * b) := by ac_rfl
    _ < 4^k * (d * b) := Nat.mul_lt_mul_of_pos_right hstrict (Nat.mul_pos hd hb)
    _ = _ := by ac_rfl

/-- The total witness cost is strictly less than half the common denominator. -/
theorem witnessCost_small (n gridSize minTests A B M L : Nat) (hM : 0 < M)
    (hlo : 2 ≤ minTests) (hn : n ≤ M * minTests)
    (hL : 1 + 2*n*gridSize ≤ L^10) (hAB : 8*M*L*A ≤ B) (hB : 0 < B) :
    2 * witnessCost n gridSize minTests A B < B^n := by
  apply cancel_scale (d := (2*M)^n) hlo (Nat.pow_pos (by omega)) (Nat.pow_pos hB)
  calc
    _ ≤ (2*M+1)^n * B^n := by
      rw [← binomial_sum n (2*M)]
      unfold witnessCost
      apply scaled_sum (xs := testLengths n minTests) List.filter_sublist
      intro ℓ hℓ
      obtain ⟨hmin, hmax⟩ := mem_testLengths.mp hℓ
      exact scaled_term hL hAB hmin hmax
    _ ≤ _ := Nat.mul_le_mul_right _ (Growth.growth hM hn)

end Plank
