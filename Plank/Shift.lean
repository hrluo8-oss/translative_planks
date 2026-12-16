module

public import Plank.Cube

/-!
# Shifts for a pair of projections

A two-coordinate shift fixes one projection and translates the other by a
prescribed amount. A finite collection of such rational shifts lies on one grid.
-/

@[expose] public section
namespace Plank.Shift

private theorem abs_scale (x y : Rat) (hx : 0 ≤ x) : (x*y).abs = x*y.abs := by
  rcases Rat.le_total (a:=0) (b:=y) with hy | hy
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg hx hy), Rat.abs_of_nonneg hy]
  · have := Rat.mul_le_mul_of_nonneg_left hy hx
    rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos hy]
    grind

private theorem abs_mul (x y : Rat) : (x*y).abs = x.abs*y.abs := by
  rcases Rat.le_total (a:=0) (b:=x) with hx | hx
  · rw [abs_scale _ _ hx, Rat.abs_of_nonneg hx]
  · rw [Rat.abs_of_nonpos hx, ← abs_scale _ _ (by grind), Rat.neg_mul, Rat.abs_neg]

private theorem factor {w d : Rat} (hd : 0 < d) (hw : d ≤ w.abs) (t : Rat) :
    ∃ q : Rat, q*w = t ∧ 0 ≤ t.abs/d ∧
      ∀ c : Rat, (-1 ≤ c ∧ c ≤ 1) → (c*q).abs ≤ t.abs/d := by
  let q := t / w
  have hq : q*w = t := Rat.div_mul_cancel (Rat.abs_pos_iff.mp (by grind))
  have hb : q.abs ≤ t.abs/d := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    calc
      _ ≤ q.abs*w.abs := Rat.mul_le_mul_of_nonneg_left hw Rat.abs_nonneg
      _ = t.abs := by rw [← abs_mul, hq]
  refine ⟨q, hq, Rat.le_trans Rat.abs_nonneg hb, ?_⟩
  intro c hc
  have hc' : c.abs ≤ 1 := by
    rcases Rat.le_total (a:=0) (b:=c) with h | h
    · rw [Rat.abs_of_nonneg h]; exact hc.2
    · rw [Rat.abs_of_nonpos h]; grind
  rw [abs_mul]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc' Rat.abs_nonneg)
  rw [Rat.one_mul]
  exact hb

/-- A large minor gives a short shift in the corresponding coordinate plane.
Only the normal of the fixed projection needs to be a unit vector. -/
theorem exists_shift {u v : Vec3 Rat} {d : Rat} (hu : UnitVec u) (hd : 0 < d)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) (t : Rat) :
    ∃ h : Vec3 Rat, dot u h = 0 ∧ dot v h = t ∧
      h.x.abs ≤ t.abs/d ∧ h.y.abs ≤ t.abs/d ∧ h.z.abs ≤ t.abs/d := by
  obtain ⟨hx, hy, hz⟩ := Cube.coordinate_bounds (x := u) (Std.le_of_eq hu)
  have hnz : -1 ≤ -u.z ∧ -u.z ≤ 1 := by grind
  rcases hdet with hw | hw
  · obtain ⟨q, hq, hb, h⟩ := factor hd hw t
    refine ⟨⟨-u.z*q, 0, u.x*q⟩, ?_, ?_, h _ hnz, ?_, h _ hx⟩
    · unfold dot; grind
    · unfold dot; grind
    · exact Rat.abs_zero ▸ hb
  · obtain ⟨q, hq, hb, h⟩ := factor hd hw t
    refine ⟨⟨0, -u.z*q, u.y*q⟩, ?_, ?_, ?_, h _ hnz, h _ hy⟩
    · unfold dot; grind
    · unfold dot; grind
    · exact Rat.abs_zero ▸ hb

private def Clears (Q : Nat) (x : Rat) : Prop := ∃ z : Int, (Q : Rat)*x = (z : Rat)

private theorem clears_den (x : Rat) : Clears x.den x := by
  refine ⟨x.num, ?_⟩
  have hx := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at hx
  calc
    _ = x * (x.den : Rat) := Rat.mul_comm _ _
    _ = ((x.num : Rat) / x.den) * x.den := congrArg (· * (x.den : Rat)) hx.symm
    _ = _ := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos))

private theorem clears_mul {Q : Nat} {x : Rat} (h : Clears Q x) (K : Nat) :
    Clears (K*Q) x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(K : Int)*z, ?_⟩
  rw [Rat.natCast_mul, Rat.mul_assoc, hz, Rat.intCast_mul, Rat.intCast_natCast]

private theorem common_den (xs : List Rat) :
    ∃ Q : Nat, 0 < Q ∧ ∀ x ∈ xs, Clears Q x := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons x xs ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    refine ⟨x.den*Q, Nat.mul_pos x.den_pos hQ, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Nat.mul_comm]; exact clears_mul (clears_den _) _
    · exact clears_mul (h y hy) _

/-- After one common rescaling, every listed shift has integer coordinates. -/
theorem common_denominator (xs : List (Vec3 Rat)) :
    ∃ Q : Nat, 0 < Q ∧ ∀ x ∈ xs, ∃ z : Vec3 Int,
      (Q : Rat)*x.x = z.x ∧ (Q : Rat)*x.y = z.y ∧ (Q : Rat)*x.z = z.z := by
  obtain ⟨Q, hQ, h⟩ := common_den (xs.flatMap fun x => [x.x, x.y, x.z])
  refine ⟨Q, hQ, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := h x.x (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)
  obtain ⟨b, hb⟩ := h x.y (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)
  obtain ⟨c, hc⟩ := h x.z (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)
  exact ⟨⟨a,b,c⟩, ha, hb, hc⟩

end Plank.Shift
