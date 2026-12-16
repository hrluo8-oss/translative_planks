module
public import Plank.Mesh
public import Plank.Denominators

/-!
# A lattice obstruction gives a certificate for closed planks

The integer box [-2Q,2Q]³, divided by 4Q, lies in the unit ball. In
coordinates scaled by N, the half-open planks have half-width s+2.
Reducing this to s+1 gives strict avoidance at either endpoint, leaving
the extra unit used to pass from grid offsets to arbitrary translations.
-/
@[expose] public section
namespace Plank.Mesh
open Lattice

/-- Convert lattice units to points in the ambient rational space. -/
def point (Q : Nat) (x : Z) : Vec3 Rat :=
  ⟨(x.x : Rat)/(4*Q), (x.y : Rat)/(4*Q), (x.z : Rat)/(4*Q)⟩

private theorem coord_sq {Q : Nat} {z : Int} (hQ : 0 < Q) (hz : z.natAbs ≤ 2*Q) :
    4 * ((z:Rat)/(4*Q)) * ((z:Rat)/(4*Q)) ≤ 1 := by
  have hq := Rat.natCast_pos.mpr hQ
  have hl := Rat.intCast_le_intCast.mpr (show -(2*(Q:Int)) ≤ z by omega)
  have hr := Rat.intCast_le_intCast.mpr (show z ≤ 2*(Q:Int) by omega)
  simp only [Rat.intCast_neg,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat] at hl hr
  let y := (z:Rat)/(4*Q)
  have h4 : 0 < 4*(Q:Rat) := by grind
  have he : y*(4*Q) = z := Rat.div_mul_cancel (Rat.ne_of_gt h4)
  have ha : 0 ≤ 1 + 2*y := by
    apply Rat.le_of_mul_le_mul_right _ h4
    grind
  have hb : 0 ≤ 1 - 2*y := by
    apply Rat.le_of_mul_le_mul_right _ h4
    grind
  have := Rat.mul_nonneg ha hb
  change 4*y*y ≤ 1
  grind

theorem point_ball {Q : Nat} {x : Z} (hQ : 0 < Q) (hx : x ∈ box Q) : InBall (point Q x) := by
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hx
  have := coord_sq hQ hx
  have := coord_sq hQ hy
  have := coord_sq hQ hz
  unfold InBall dot point
  grind

theorem point_projection {Q : Nat} (hQ : 0 < Q) (u : Vec3 Rat) (x : Z) :
    4*(Q:Rat)*dot u (point Q x) = proj u x := by
  have hq := Rat.natCast_pos.mpr hQ
  have h4 : 0 < 4*(Q:Rat) := by grind
  have he (z : Int) : (z:Rat)/(4*Q)*(4*Q) = z := Rat.div_mul_cancel (Rat.ne_of_gt h4)
  have h₁ := congrArg (fun t => u.x * t) (he x.x)
  have h₂ := congrArg (fun t => u.y * t) (he x.y)
  have h₃ := congrArg (fun t => u.z * t) (he x.z)
  unfold dot point proj
  grind

variable {N s J : Nat}

theorem outside_of_miss (m : Mesh N s J) (hN : 0 < N) {u : Vec3 Rat} {x : Z} {a : Rat}
    (hh : slab u (4*(m.D:Rat)*a) m.r x = false) :
    Outside ((N:Rat)*dot u (point m.Q x)) a ((s:Rat)+1) := by
  have hp := point_projection (Nat.mul_pos m.pos hN) u x
  rw [Rat.natCast_mul] at hp
  have hd := Rat.natCast_pos.mpr m.pos
  have h4 : 0 < 4*(m.D:Rat) := by grind
  have hb := of_decide_eq_false hh
  unfold r latticeRadius at hb
  by_cases hl : proj u x < 4*(m.D:Rat)*a - 4*(m.D:Rat)*((s:Rat)+2)
  · left
    apply Std.not_le.mp
    intro h
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h4)
    grind
  · right
    apply Std.not_le.mp
    intro h
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h4)
    grind

/-- One tuple defeating every lattice placement gives a single common
denominator for the normals and all the grid witnesses. -/
theorem certificate (m : Mesh N s J) (hN : 0 < N)
    (u : Fin N → Vec3 Rat) (hu : ∀ i, UnitVec (u i))
    (hgap : ∀ j : Fin N → Slot N, ∃ x ∈ box m.Q,
      ∀ i, slab (u i) (4*(m.D:Rat)*slotValue (j i)) m.r x = false) :
    ∃ (D : Nat) (v : Fin N → Vec3 Int), GridCertificate N s D v := by
  apply certificate_of_rational u ((box m.Q).map (point m.Q)) hu
  intro j
  obtain ⟨x,hx,hh⟩ := hgap j
  exact ⟨point m.Q x, List.mem_map.mpr ⟨x,hx,rfl⟩, point_ball (Nat.mul_pos m.pos hN) hx,
    fun i => m.outside_of_miss hN (hh i)⟩

end Plank.Mesh
