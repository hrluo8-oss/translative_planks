module
public import Plank.Normals
public import Plank.Cube
public import Plank.Shells
public import Plank.Shift

/-! # A concrete square array of rational unit normals -/
@[expose] public section
namespace Plank.Reservoir
open Shells

def normal (q : Rat) (c : Point) : Vec3 Rat :=
  Normals.u (q * c.1) (q * c.2)

theorem unit (q : Rat) (c : Point) : UnitVec (normal q c) := Normals.unit _ _

variable {N : Nat} {q : Rat} {c v : Point}

private theorem inside (hq : 0 < q) (hn : q*N = 1/4) {i : Nat} (hi : i < N) :
    0 ≤ q*i ∧ q*i ≤ 1/4 := by
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hi))
    (Rat.le_of_lt hq)
  exact ⟨Rat.mul_nonneg (Rat.le_of_lt hq) Rat.natCast_nonneg, by grind⟩

theorem vertical (hq : 0 < q) (hn : q*N = 1/4) (hc : c ∈ grid N) :
    1/2 ≤ (normal q c).z ∧ (normal q c).z ≤ 1 := by
  obtain ⟨hi,hj⟩ := mem_grid.mp hc
  exact ⟨Normals.z_lower (inside hq hn hi) (inside hq hn hj),
    (Cube.coordinate_bounds (x := normal q c) (Std.le_of_eq (unit q c))).2.2.2⟩

private theorem axis_abs (hq : 0 < q) (i j : Nat) :
    (q*i - q*j).abs = q * (axisDist i j : Rat) := by
  by_cases hi : i ≤ j
  · have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hi) (Rat.le_of_lt hq)
    have he := congrArg (fun k : Nat => (k:Rat)) (show axisDist i j + i = j by unfold axisDist; omega)
    simp only [Rat.natCast_add] at he
    rw [Rat.abs_of_nonpos (by grind)]
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_not_le hi))
      (Rat.le_of_lt hq)
    have he := congrArg (fun k : Nat => (k:Rat)) (show axisDist i j + j = i by unfold axisDist; omega)
    simp only [Rat.natCast_add] at he
    rw [Rat.abs_of_nonneg (by grind)]
    grind

theorem separated (hq : 0 < q) (hn : q*N = 1/4) (hc : c ∈ grid N) (hv : v ∈ grid N) :
    let u := normal q c
    let w := normal q v
    q * radius c v / 2 ≤ (u.x*w.z-u.z*w.x).abs ∨
    q * radius c v / 2 ≤ (u.y*w.z-u.z*w.y).abs := by
  obtain ⟨hi,hj⟩ := mem_grid.mp hc
  obtain ⟨hk,hl⟩ := mem_grid.mp hv
  dsimp only [normal, radius]
  by_cases ht : axisDist c.2 v.2 ≤ axisDist c.1 v.1
  · left
    rw [Nat.max_eq_left ht, ← axis_abs hq]
    apply Normals.det_x (inside hq hn hi) (inside hq hn hj) (inside hq hn hk) (inside hq hn hl)
    rw [axis_abs hq, axis_abs hq]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ht) (Rat.le_of_lt hq)
  · right
    have ht' := Nat.le_of_not_le ht
    rw [Nat.max_eq_right ht', ← axis_abs hq]
    apply Normals.det_y (inside hq hn hi) (inside hq hn hj) (inside hq hn hk) (inside hq hn hl)
    rw [axis_abs hq, axis_abs hq]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ht') (Rat.le_of_lt hq)

/-- Translate the second plank without affecting the first projection.
With q=1/(4N), each coordinate moves by at most 8N |t| / radius. -/
theorem translate (hq : 0 < q) (hn : q*N = 1/4) (hc : c ∈ grid N)
    (hv : v ∈ grid N) (hr : 0 < radius c v) (t : Rat) :
    ∃ h : Vec3 Rat, dot (normal q c) h = 0 ∧ dot (normal q v) h = t ∧
      h.x.abs ≤ t.abs/(q*radius c v/2) ∧ h.y.abs ≤ t.abs/(q*radius c v/2) ∧
      h.z.abs ≤ t.abs/(q*radius c v/2) := by
  have hpos := Rat.mul_pos hq (Rat.natCast_pos.mpr hr)
  exact Shift.exists_shift (unit q c) (by grind) (separated hq hn hc hv) t

end Plank.Reservoir
