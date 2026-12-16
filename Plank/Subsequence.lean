module
public import Plank.Certificate
public import Plank.Scales

/-! # Passing from a geometric subsequence to all large sizes

Use a tuple from the next size and keep its first n entries. Extra
planks may be placed at arbitrary offsets when choosing a missed point.
-/
@[expose] public section
namespace Plank
open Std Lean.Grind
attribute [local instance] Semiring.natCast

private theorem bracket (b : Nat) (hb : 0 < b) {n : Nat} (hn : 2^(3*b) ≤ n) :
    ∃ s : Nat, n ≤ 2^(b*(s+2)) ∧ 2^(b*(s+2)) ≤ 2^b * n ∧ n.log2 ≤ (3*b)*s := by
  have np := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have l := (Nat.le_log2 (Nat.ne_of_gt np)).mpr hn
  let m := n.log2 / b
  have hm : 3 ≤ m := (Nat.le_div_iff_mul_le hb).mpr l
  have hm' : m*b ≤ n.log2 := Nat.div_mul_le_self _ _
  have lo : 2^(m*b) ≤ n := (Nat.le_log2 (Nat.ne_of_gt np)).mp hm'
  have hi : n.log2 < (m+1)*b := by
    have h : n.log2 / b < m+1 := Nat.lt_succ_self _
    exact (Nat.div_lt_iff_lt_mul hb).mp h
  refine ⟨m-1,?_,?_,?_⟩
  · rw [show b*(m-1+2) = (m+1)*b by rw [Nat.mul_comm]; congr 1; omega]
    exact Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt np)).mp hi)
  · rw [show b*(m-1+2) = b + m*b by
      rw [Nat.mul_comm, show m-1+2=m+1 by omega, Nat.succ_mul,Nat.add_comm], Nat.pow_add]
    exact Nat.mul_le_mul_left _ lo
  · have h : m+1 ≤ 3*(m-1) := by omega
    have h' := Nat.mul_le_mul_right b h
    have he : 3*(m-1)*b = 3*b*(m-1) := by
      rw [Nat.mul_assoc,Nat.mul_comm (m-1) b,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt hi) (he ▸ h')

private theorem resize {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {m n k s : Nat} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hnum : n.log2*m ≤ s*(k*n))
    {y a : R} (h : Outside ((m:R) * y) ((m:R) * a) (s:R)) :
    Outside ((k:R)*((n:R)*y)) ((k:R)*((n:R)*a)) (n.log2:R) := by
  have hs := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hnum
  simp only [Semiring.natCast_mul] at hs
  have hp := OrderedRing.pos_natCast_of_pos (R:=R) m hm
  have hkn := OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R:=R) k hk)
    (OrderedRing.pos_natCast_of_pos (R:=R) n hn)
  rcases h with h|h
  · left
    have := OrderedRing.mul_lt_mul_of_pos_left h hkn
    apply Std.not_le.mp
    intro hbad
    have := OrderedRing.mul_le_mul_of_nonneg_left hbad (Std.le_of_lt hp)
    grind
  · right
    have := OrderedRing.mul_lt_mul_of_pos_left h hkn
    apply Std.not_le.mp
    intro hbad
    have := OrderedRing.mul_le_mul_of_nonneg_left hbad (Std.le_of_lt hp)
    grind

theorem lower_of_geometric_sizes (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (b : Nat) (hb : 0 < b)
    (build : ∀ s : Nat, ∃ (D : Nat) (u : Fin (2^(b*(s+2))) → Vec3 Int),
      GridCertificate (2^(b*(s+2))) s D u) : LogLowerBound R := by
  let K := 3*b * 2^b
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) hb) (Nat.pow_pos (by decide))
  have hN : 0 < 2^(3*b) := Nat.pow_pos (by decide)
  refine ⟨K,2^(3*b),hK,hN,?_⟩
  intro n hn
  obtain ⟨s,hlo,hhi,hlog⟩ := bracket b hb hn
  obtain ⟨D,u,cert⟩ := build s
  have hp := OrderedRing.pos_natCast_of_pos (R:=R) D cert.positive
  obtain ⟨hu,hg⟩ := cert.transfer (Field.mul_inv_cancel (Preorder.ne_of_gt hp))
  have miss := misses_of_grid hu hg
  refine ⟨fun i => scaledVec ((D:R)⁻¹) (u (Fin.castLE hlo i)),fun i => hu _,?_⟩
  intro a
  let a' := fun i : Fin (2^(b*(s+2))) => if h : i.val < n then a ⟨i.val,h⟩ else (0:R)
  obtain ⟨x,hx,hout⟩ := miss a'
  have hnum : n.log2 * 2^(b*(s+2)) ≤ s * (K*n) := by
    have h := Nat.mul_le_mul hlog hhi
    apply Nat.le_trans h
    rw [Nat.mul_comm (3*b) s]
    simp only [K,Nat.mul_assoc,Nat.le_refl]
  refine ⟨x,hx,?_⟩
  intro i
  have e : a' (Fin.castLE hlo i) = a i := by simp [a']
  have h := hout (Fin.castLE hlo i)
  rw [e] at h
  exact resize (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le hN hn) hK hnum h

set_option exponentiation.threshold 1024 in
theorem lower_of_sparse_certificates (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (build : ∀ s : Nat, ∃ (D : Nat) (u : Fin (Scale.n s) → Vec3 Int),
      GridCertificate (Scale.n s) s D u) : LogLowerBound R := by
  apply lower_of_geometric_sizes R (4096*512) (by decide)
  intro s
  have h : Scale.n s = 2^((4096*512)*(s+2)) := by
    unfold Scale.n Scale.T Scale.k
    rw [← Nat.pow_mul,Nat.mul_assoc,Nat.mul_comm (s+2) 512,← Nat.mul_assoc]
  rw [← h]
  exact build s

end Plank
