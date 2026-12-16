module

public import Plank.Offset

/-!
# A finite grid for the upper bound

In coordinates scaled by m, every point of the ball is within one unit
in each coordinate of a grid point. A unit normal changes the projection
by at most three. We can spend one more unit to round the offset.
-/

@[expose] public section
namespace Plank.Cube
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem coordinate_bounds {x : Vec3 R} (h : InBall x) :
    (-1 ≤ x.x ∧ x.x ≤ 1) ∧ (-1 ≤ x.y ∧ x.y ≤ 1) ∧ (-1 ≤ x.z ∧ x.z ≤ 1) := by
  have hx := dot_bounds (u := ⟨1,0,0⟩) (by unfold UnitVec dot; grind) h
  have hy := dot_bounds (u := ⟨0,1,0⟩) (by unfold UnitVec dot; grind) h
  have hz := dot_bounds (u := ⟨0,0,1⟩) (by unfold UnitVec dot; grind) h
  unfold dot at hx hy hz
  grind

theorem slot_bounds {m : Nat} (j : Slot m) :
    -(m:R) ≤ slotValue j ∧ slotValue j ≤ (m:R) := by
  have h := OrderedRing.natCast_nonneg (R := R) (a := j.val)
  have h' := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.le_of_lt_succ j.isLt)
  rw [Semiring.natCast_add] at h'
  unfold slotValue
  grind

theorem round {m : Nat} (a : R) (ha : -(m:R) ≤ a ∧ a ≤ (m:R)) :
    ∃ j : Slot m, slotValue j ≤ a ∧ a ≤ slotValue j + 1 := by
  obtain ⟨j,hj,hl,hr⟩ := round_down (m+m) (a + (m:R)) (by grind)
    (by rw [Semiring.natCast_add]; grind)
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩, ?_⟩
  change (j:R) - (m:R) ≤ a ∧ a ≤ (j:R) - (m:R) + 1
  grind

theorem mul_box {b t u : R} (hu : -1 ≤ u ∧ u ≤ 1) (ht : -b ≤ t ∧ t ≤ b) :
    -b ≤ u * t ∧ u * t ≤ b := by
  by_cases h : 0 ≤ t
  · have := OrderedRing.mul_le_mul_of_nonneg_right hu.1 h
    have := OrderedRing.mul_le_mul_of_nonneg_right hu.2 h
    grind
  · have hn : 0 ≤ -t := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right hu.1 hn
    have := OrderedRing.mul_le_mul_of_nonneg_right hu.2 hn
    grind

theorem projection_box {b : R} {u x : Vec3 R} (hu : UnitVec u)
    (hx : -b ≤ x.x ∧ x.x ≤ b) (hy : -b ≤ x.y ∧ x.y ≤ b) (hz : -b ≤ x.z ∧ x.z ≤ b) :
    -(b+b+b) ≤ dot u x ∧ dot u x ≤ b+b+b := by
  obtain ⟨h1,h2,h3⟩ := coordinate_bounds (x := u) (Std.le_of_eq hu)
  have := mul_box h1 hx
  have := mul_box h2 hy
  have := mul_box h3 hz
  unfold dot
  grind

def cube (m : Nat) : List (Vec3 (Slot m)) :=
  (List.finRange (m+m+1)).flatMap fun i =>
    (List.finRange (m+m+1)).flatMap fun j =>
      (List.finRange (m+m+1)).map fun k => ⟨i,j,k⟩

theorem mem_cube {m : Nat} (v : Vec3 (Slot m)) : v ∈ cube m := by
  apply List.mem_flatMap.mpr
  exact ⟨v.x, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨v.y, List.mem_finRange _, List.mem_map.mpr ⟨v.z, List.mem_finRange _, rfl⟩⟩⟩

private theorem flat_size {α β : Type} (xs : List α) (f : α → List β)
    (c : Nat) (h : ∀ a, (f a).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm c]

theorem cube_size (m : Nat) : (cube m).length = (m+m+1)^3 := by
  unfold cube
  rw [flat_size _ _ ((m+m+1)*(m+m+1)) _]
  · simp only [List.length_finRange, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  · intro a
    rw [flat_size _ _ (m+m+1) (fun _ => by simp)]
    simp

def value {m : Nat} (v : Vec3 (Slot m)) : Vec3 R :=
  ⟨slotValue v.x, slotValue v.y, slotValue v.z⟩

theorem offsets {m : Nat} {u : Vec3 R} (hu : UnitVec u) (v : Vec3 (Slot m)) :
    ∃ j : Slot (m+m+m), slotValue j ≤ dot u (value v) ∧ dot u (value v) ≤ slotValue j + 1 := by
  apply round
  simp only [Semiring.natCast_add]
  exact projection_box hu (slot_bounds v.x) (slot_bounds v.y) (slot_bounds v.z)

theorem round_point (m : Nat) {x : Vec3 R} (hx : InBall x) :
    ∃ v : Vec3 (Slot m), ∀ u, UnitVec u →
      -3 ≤ (m:R) * dot u x - dot u (value v) ∧ (m:R) * dot u x - dot u (value v) ≤ 3 := by
  obtain ⟨h1,h2,h3⟩ := coordinate_bounds hx
  have near (t : R) (h : -1 ≤ t ∧ t ≤ 1) :
      ∃ j : Slot m, -1 ≤ (m:R)*t - slotValue j ∧ (m:R)*t - slotValue j ≤ 1 := by
    have hm : 0 ≤ (m:R) := OrderedRing.natCast_nonneg
    have := OrderedRing.mul_le_mul_of_nonneg_left h.1 hm
    have := OrderedRing.mul_le_mul_of_nonneg_left h.2 hm
    obtain ⟨j,hj⟩ := round (m := m) ((m:R)*t) (by grind)
    exact ⟨j, by grind⟩
  obtain ⟨i,hi⟩ := near x.x h1
  obtain ⟨j,hj⟩ := near x.y h2
  obtain ⟨k,hk⟩ := near x.z h3
  refine ⟨⟨i,j,k⟩, ?_⟩
  intro u hu
  have hb := projection_box (x := ⟨(m:R)*x.x - slotValue i, (m:R)*x.y - slotValue j,
    (m:R)*x.z - slotValue k⟩) (b := 1) hu hi hj hk
  unfold value dot
  unfold dot at hb
  grind

end Plank.Cube
