module
public import Plank.Product

/-!
# Counting integer points in a Euclidean shell

In the cube of radius M we retain all integer vectors with Euclidean norm
between M/2 and M. The shell contains a box with side length at least
M/(2d) in each coordinate. Its share of the cube thus has a positive
lower bound depending only on d.
-/

@[expose] public section
namespace Plank.Annulus
open Product

/-- The integers in [-M,M]. -/
def axis (M : Nat) : List Int :=
  (List.range (2*M+1)).map fun (k : Nat) => (k : Int) - (M : Int)

@[simp] theorem axis_length (M : Nat) : (axis M).length = 2*M+1 := by
  simp [axis]

theorem axis_nodup (M : Nat) : (axis M).Nodup := by
  unfold axis List.Nodup
  apply List.Pairwise.map
  · intro a b h
    change a ≠ b at h
    change (a : Int) - M ≠ (b : Int) - M
    omega
  · exact List.nodup_range

theorem mem_axis {M : Nat} {z : Int} : z ∈ axis M ↔ -(M : Int) ≤ z ∧ z ≤ M := by
  simp only [axis, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨(z + M).toNat, by omega, by omega⟩

/-- All points in the integer shell, with no weighting. -/
def shell (d M : Nat) : List (Fin d → Int) :=
  (draws (axis M) d).filter fun z => decide
    ((M : Int)^2 ≤ 4*((List.finRange d).map fun i => z i * z i).sum ∧
      ((List.finRange d).map fun i => z i * z i).sum ≤ (M : Int)^2)

theorem shell_sublist (d M : Nat) :
    (shell d M).Sublist (draws (axis M) d) := List.filter_sublist

theorem mem_shell {d M : Nat} {z : Fin d → Int} :
    z ∈ shell d M ↔ (∀ i, z i ∈ axis M) ∧
      ((M : Int)^2 ≤ 4*((List.finRange d).map fun i => z i * z i).sum ∧
       ((List.finRange d).map fun i => z i * z i).sum ≤ (M : Int)^2) := by
  simp only [shell, List.mem_filter, mem_draws, decide_eq_true_eq]


theorem draws_nodup {α : Type} {xs : List α} (hx : xs.Nodup) (d : Nat) :
    (draws xs d).Nodup := by
  induction d with
  | zero => simp [draws]
  | succ d ih =>
    rw [draws, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro u _
      refine List.Pairwise.map _ ?_ ih
      intro y z h e
      apply h
      funext i
      simpa [prepend] using congrFun e i.succ
    · apply List.Pairwise.imp _ hx
      intro u v huv x hx' y hy' hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy'
      apply huv
      simpa [prepend] using congrFun hxy 0

theorem shell_nodup (d M : Nat) : (shell d M).Nodup :=
  (shell_sublist d M).nodup (draws_nodup (axis_nodup M) d)

/-- A vector with entries between 0 and b contributes at most bM per coordinate. -/
private theorem tail_bound {n M b : Nat} (hb : b ≤ M) (z : Fin n → Int)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ b) (is : List (Fin n)) :
    0 ≤ (is.map fun i => z i * z i).sum ∧
      (is.map fun i => z i * z i).sum ≤ ((is.length * b : Nat) : Int) * M := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Int.natCast_add,
      Int.add_mul, Int.add_comm _ ((b : Int) * M)]
    obtain ⟨hi, hi'⟩ := hz i
    exact ⟨Int.add_nonneg (Int.mul_nonneg hi hi) ih.1,
      Int.add_le_add (Int.mul_le_mul hi' (by omega) hi (by omega)) ih.2⟩

/-- The first coordinate starts halfway along the axis. -/
private def box {n : Nat} (M : Nat) (x : Fin (n+1) → Nat) : Fin (n+1) → Int :=
  fun i => (x i : Int) + (if i.val = 0 then (((M+1)/2 : Nat) : Int) else 0)

private theorem box_inj {n M : Nat} {x y : Fin (n+1) → Nat} (h : box M x = box M y) : x = y := by
  funext i
  have := congrFun h i
  unfold box at this
  omega

private theorem box_mem {M n b : Nat} (hb : 2 * (n+1) * b ≤ M)
    {x : Fin (n+1) → Nat} (hx : ∀ i, x i ≤ b) :
    box M x ∈ shell (n+1) M := by
  rw [Nat.mul_assoc, Nat.succ_mul n b] at hb
  rw [mem_shell]
  constructor
  · intro i
    rw [mem_axis, box]
    have := hx i
    split <;> omega
  · let z := box M x
    have hx₀ := hx 0
    have h₀ : 0 ≤ z 0 ∧ z 0 ≤ M ∧ (M : Int) ≤ 2 * z 0 ∧
        z 0 + ((n * b : Nat) : Int) ≤ M := by
      simp only [z, box, Fin.val_zero, ite_true]
      omega
    obtain ⟨hpos, hle, hlo, hhi⟩ := h₀
    have ht := tail_bound (n := n) (M := M) (b := b) (by omega)
      (fun i => z i.succ) (by
        intro i
        have h := hx i.succ
        simp only [z, box, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Int.add_zero]
        omega) (List.finRange n)
    rw [List.length_finRange] at ht
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Int.pow_succ, Int.pow_one]
    simp only [Function.comp_def]
    have hl := Int.mul_le_mul hlo hlo (by omega) (by omega)
    have hu := Int.mul_le_mul_of_nonneg_left hle hpos
    have hu' := Int.mul_le_mul_of_nonneg_right hhi (show (0 : Int) ≤ M by omega)
    rw [Int.add_mul] at hu'
    rw [Int.mul_assoc, ← Int.mul_assoc (z 0), Int.mul_comm (z 0) 2,
      Int.mul_assoc (2 : Int), ← Int.mul_assoc (2 : Int)] at hl
    dsimp only [z] at ht hu hu' hl
    omega


/-- The shell contains all the images of the box {0,...,b}^d translated
by ceil(M/2) along its first axis. -/
theorem box_count (d M b : Nat) (hd : 0 < d) (hb : 2 * d * b ≤ M) :
    (b+1)^d ≤ (shell d M).length := by
  cases d with
  | zero => omega
  | succ n =>
    let xs := draws (List.range (b+1)) (n+1)
    have hn : (xs.map (box M)).Nodup :=
      List.Pairwise.map _ (fun _ _ h e => h (box_inj e)) (draws_nodup List.nodup_range _)
    have hs : xs.map (box M) ⊆ shell (n+1) M := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      apply box_mem hb
      intro i
      exact Nat.le_of_lt_succ (List.mem_range.mp (mem_draws.mp hx i))
    simpa only [xs, List.length_map, draws_length, List.length_range] using
      hn.length_le_of_subset hs

/-- The number of integer points in the ambient cube is at most (4d)^d
times the number of shell points. The bound holds for every M. -/
theorem shell_count (d M : Nat) (hd : 0 < d) :
    (2*M+1)^d ≤ (4*d)^d * (shell d M).length := by
  have h := Nat.lt_mul_div_succ M (show 0 < 2*d by omega)
  have hside : 2*M+1 ≤ 4*d*(M/(2*d)+1) := by
    rw [show 4*d = 2*(2*d) by omega, Nat.mul_assoc]
    omega
  have hp := Nat.pow_le_pow_left hside d
  rw [Nat.mul_pow] at hp
  exact Nat.le_trans hp (Nat.mul_le_mul_left _ (box_count d M _ hd (Nat.mul_div_le M (2*d))))

theorem shell_bound (d : Nat) (hd : 3 ≤ d) :
    ∃ A M₀ : Nat, 0 < A ∧ 0 < M₀ ∧ ∀ M ≥ M₀, (2*M+1)^d ≤ A * (shell d M).length :=
  ⟨(4*d)^d, 1, Nat.pow_pos (by omega), by decide, fun M _ => shell_count d M (by omega)⟩

end Plank.Annulus
