module
public import Plank.Comparison

/-!
# Parameter choices

The integer s controls the scaled half-width. Work first on a geometric
subsequence of sizes, so all powers used in the proof have integer exponents.
-/

@[expose] public section
namespace Plank.Scale

def k (s : Nat) : Nat := 4096*(s+2)
def T (s : Nat) : Nat := 2^(k s)
def n (s : Nat) : Nat := (T s)^512
def J (s : Nat) : Nat := (T s)^16
def B (s : Nat) : Nat := (T s)^120

def params (s size : Nat) : Params where
  β := 1 / (J s : Rat)
  k := 3*k s
  L := 1024*(s+2)*J s
  a := (size:Rat) / (T s : Rat)^600
  t := (size:Rat) / (T s : Rat)^600
  τ := (size:Rat) / (2 * (T s : Rat)^513)
  gap := (size:Rat) / (T s : Rat)
  K := (size:Rat) / (T s : Rat)^511
  minTests := (T s)^508

theorem T_ge (s : Nat) : 4096*(s+2) ≤ T s := Nat.le_of_lt Nat.lt_two_pow_self

theorem T_large (s : Nat) : 2^20 ≤ T s := by
  unfold T k
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem T_pos (s : Nat) : 0 < T s := Nat.pow_pos (by decide)

set_option exponentiation.threshold 1024 in
theorem n_pos (s : Nat) : 0 < n s := by
  unfold n
  exact Nat.pow_pos (n := 512) (T_pos s)

theorem J_pos (s : Nat) : 0 < J s := Nat.pow_pos (T_pos s)

end Plank.Scale
