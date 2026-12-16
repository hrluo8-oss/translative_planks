module
public import Plank.Offset

/-!
# Rational unit normals

The parameters a and b range over the square [0, 1/4]². The larger coordinate
gap gives a lower bound on the corresponding two-by-two determinant. Thus a
separated grid of parameters gives separated directions with rational entries.
-/
@[expose] public section
namespace Plank.Normals

/-- Inverse stereographic coordinates with u(0,0) at the north pole. -/
def u (a b : Rat) : Vec3 Rat :=
  let s := a^2 + b^2
  ⟨2*a / (1+s), 2*b / (1+s), (1-s) / (1+s)⟩

private theorem denom_pos (a b : Rat) : 0 < 1 + (a^2 + b^2) := by
  have := Lean.Grind.OrderedRing.sq_nonneg (a := a)
  have := Lean.Grind.OrderedRing.sq_nonneg (a := b)
  grind

private theorem scaled (a b : Rat) :
    (u a b).x * (1 + (a^2 + b^2)) = 2*a ∧
    (u a b).y * (1 + (a^2 + b^2)) = 2*b ∧
    (u a b).z * (1 + (a^2 + b^2)) = 1 - (a^2 + b^2) := by
  have ne := (Rat.ne_of_lt (denom_pos a b)).symm
  exact ⟨Rat.div_mul_cancel ne, Rat.div_mul_cancel ne, Rat.div_mul_cancel ne⟩

private theorem dot_scale (v : Vec3 Rat) (d : Rat) :
    dot v v * (d*d) = (v.x*d)^2 + (v.y*d)^2 + (v.z*d)^2 := by
  unfold dot
  grind

theorem unit (a b : Rat) : UnitVec (u a b) := by
  let d := 1 + (a^2 + b^2)
  have hd : 0 < d*d := Rat.mul_pos (denom_pos a b) (denom_pos a b)
  have h : dot (u a b) (u a b) * (d*d) = d*d := by
    obtain ⟨hx,hy,hz⟩ := scaled a b
    unfold d
    rw [dot_scale, hx, hy, hz]
    grind
  unfold UnitVec
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [h,Rat.one_mul]; exact Rat.le_refl) hd)
    (Rat.le_of_mul_le_mul_right (by rw [h,Rat.one_mul]; exact Rat.le_refl) hd)

variable {a b a' b' : Rat}

private theorem radius_le (ha : 0 ≤ a ∧ a ≤ 1/4) (hb : 0 ≤ b ∧ b ≤ 1/4) :
    a^2 + b^2 ≤ 1/8 := by
  have := Rat.mul_le_mul_of_nonneg_right ha.2 ha.1
  have := Rat.mul_le_mul_of_nonneg_right hb.2 hb.1
  grind

theorem z_lower (ha : 0 ≤ a ∧ a ≤ 1/4) (hb : 0 ≤ b ∧ b ≤ 1/4) :
    1/2 ≤ (u a b).z := by
  apply Rat.le_of_mul_le_mul_right _ (denom_pos a b)
  rw [(scaled a b).2.2]
  have := radius_le ha hb
  grind

/-- Each squared coordinate can drop by at most half the larger gap. -/
private theorem square_loss {x y δ : Rat} (hx : 0 ≤ x ∧ x ≤ 1/4)
    (hy : 0 ≤ y ∧ y ≤ 1/4) (hd : 0 ≤ δ) (h : -δ ≤ x-y) :
    -δ/2 ≤ x^2-y^2 := by
  have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x+y by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show x+y ≤ 1/2 by grind) hd
  grind

private theorem numerator_bound {s t : Rat} (hs : s ≤ 1/8) (ht : t ≤ 1/8)
    (hpos : 0 < 1+t) (ha' : 0 ≤ a' ∧ a' ≤ 1/4)
    (hd : 0 ≤ a-a') (hloss : -(a-a') ≤ s-t) :
    (a-a')/2 * ((1+s)*(1+t)) ≤ 2*a*(1-t) - (1-s)*(2*a') := by
  have hprod : (1+s)*(1+t) ≤ 2 := by
    have := Rat.mul_le_mul_of_nonneg_right (show 1+s ≤ 9/8 by grind) (Rat.le_of_lt hpos)
    grind
  have := Rat.mul_le_mul_of_nonneg_left hprod (show 0 ≤ (a-a')/2 by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show 7/8 ≤ 1-t by grind) hd
  have := Rat.mul_le_mul_of_nonneg_left hloss ha'.1
  have := Rat.mul_le_mul_of_nonneg_right ha'.2 hd
  grind

private theorem det_scale (v w : Vec3 Rat) (d e : Rat) :
    (v.x*w.z - v.z*w.x) * (d*e) = (v.x*d)*(w.z*e) - (v.z*d)*(w.x*e) := by
  grind

private theorem det_x_pos (ha : 0 ≤ a ∧ a ≤ 1/4) (hb : 0 ≤ b ∧ b ≤ 1/4)
    (ha' : 0 ≤ a' ∧ a' ≤ 1/4) (hb' : 0 ≤ b' ∧ b' ≤ 1/4)
    (h : (b-b').abs ≤ a-a') :
    (a-a')/2 ≤ (u a b).x * (u a' b').z - (u a b).z * (u a' b').x := by
  have hd : 0 ≤ a-a' := by unfold Rat.abs at h; grind
  have h₁ := square_loss ha ha' hd (by grind)
  have h₂ := square_loss hb hb' hd (by unfold Rat.abs at h; grind)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (denom_pos a b) (denom_pos a' b'))
  rw [det_scale, (scaled a b).1, (scaled a b).2.2, (scaled a' b').1, (scaled a' b').2.2]
  exact numerator_bound (radius_le ha hb) (radius_le ha' hb') (denom_pos a' b')
    ha' hd (by grind)

/-- The xz determinant when the first parameter has the larger gap. -/
theorem det_x (ha : 0 ≤ a ∧ a ≤ 1/4) (hb : 0 ≤ b ∧ b ≤ 1/4)
    (ha' : 0 ≤ a' ∧ a' ≤ 1/4) (hb' : 0 ≤ b' ∧ b' ≤ 1/4)
    (h : (b-b').abs ≤ (a-a').abs) :
    (a-a').abs / 2 ≤ ((u a b).x * (u a' b').z - (u a b).z * (u a' b').x).abs := by
  have le_abs (x : Rat) : x ≤ x.abs := by unfold Rat.abs; grind
  rcases (Rat.le_total : a' ≤ a ∨ a ≤ a') with hge | hle
  · rw [Rat.abs_of_nonneg (show 0 ≤ a-a' by grind)] at h ⊢
    exact Rat.le_trans (det_x_pos ha hb ha' hb' h) (le_abs _)
  · rw [Rat.abs_sub_comm (x := b), Rat.abs_sub_comm (x := a),
        Rat.abs_of_nonneg (show 0 ≤ a'-a by grind)] at h
    rw [Rat.abs_sub_comm (x := a), Rat.abs_of_nonneg (show 0 ≤ a'-a by grind),
      Rat.abs_sub_comm, Rat.mul_comm (u a b).z, Rat.mul_comm (u a b).x]
    exact Rat.le_trans (det_x_pos ha' hb' ha hb h) (le_abs _)

/-- The yz determinant follows by interchanging the parameter axes. -/
theorem det_y (ha : 0 ≤ a ∧ a ≤ 1/4) (hb : 0 ≤ b ∧ b ≤ 1/4)
    (ha' : 0 ≤ a' ∧ a' ≤ 1/4) (hb' : 0 ≤ b' ∧ b' ≤ 1/4)
    (h : (a-a').abs ≤ (b-b').abs) :
    (b-b').abs / 2 ≤ ((u a b).y * (u a' b').z - (u a b).z * (u a' b').y).abs := by
  simpa only [u, Rat.add_comm (b^2) (a^2), Rat.add_comm (b'^2) (a'^2)] using
    det_x hb ha hb' ha' h

end Plank.Normals
