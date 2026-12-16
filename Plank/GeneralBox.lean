module
public import Plank.GeneralSlice
public import Plank.BoxCount
import all Plank.BoxCount

/-!
# Slab counts for a fixed first pivot

After freezing one horizontal coordinate, the first vertical coefficient
equals one. No lower bound on the second vertical coefficient is needed.
-/

@[expose] public section
namespace Plank.GeneralLattice
open Lattice

theorem single_count (a : Rat) {Q : Nat} {u : Vec3 Rat} {r : Rat}
    (hQ : 0 < Q) (hu : u.z = 1) (hr : 1 ≤ r) :
    ((box Q).countP (slab u a r) : Rat) ≤ 125 * (Q : Rat)^2 * r :=
  Lattice.single_count a hQ (by grind) hr

private theorem plane_bound {Q : Nat} {r h d ux uz vx vz : Rat}
    (a b : Rat) (f : Int → Int → Bool)
    (hu : uz = 1) (hv : -1 ≤ vz ∧ vz ≤ 1)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (ux*vz-uz*vx).abs)
    (hf : ∀ x z, f x z = true → Slice.good ux uz vx vz a b r h x z = true) :
    (((axis Q).map fun i => (axis Q).countP (f i)).sum : Rat) ≤ 25 * r * h / d := by
  rw [Lattice.slice_formula]
  have hle : Slice.count (axis Q) (axis Q) f ≤
      Slice.count (axis Q) (axis Q) (Slice.good ux uz vx vz a b r h) :=
    List.countP_mono_left (fun x _ hx => hf x.1 x.2 hx)
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr hle)
    (GeneralSlice.count_le (axis_nodup Q) (axis_nodup Q) hu hv hr hh hd hd1 hdet)

/-- The vertical component of v may vanish. The widths r and h are independent. -/
theorem pair_count (a b : Rat) {Q : Nat} {u v : Vec3 Rat} {r h d : Rat}
    (hQ : 0 < Q) (hu : u.z = 1) (hv : -1 ≤ v.z ∧ v.z ≤ 1)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).countP (fun x => slab u a r x && slab v b h x) : Rat) ≤
      125 * (Q : Rat) * r * h / d := by
  rw [box_count]
  apply Rat.le_trans (b := 5*(Q:Rat)*(25*r*h/d)) _ (by grind)
  rcases hdet with hx|hy
  · rw [Lattice.swap_sum (axis Q) (axis Q) (fun i j =>
      (axis Q).countP (fun k => slab u a r ⟨i,j,k⟩ && slab v b h ⟨i,j,k⟩))]
    apply Lattice.one_axis hQ
    intro j
    exact plane_bound (a-u.y*j) (b-v.y*j)
      (fun i k => slab u a r ⟨i,j,k⟩ && slab v b h ⟨i,j,k⟩)
      hu hv hr hh hd hd1 hx (by
        intro i k hp
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hp
        apply decide_eq_true
        have h₁' := slab_abs h₁
        have h₂' := slab_abs h₂
        simp only [proj] at h₁' h₂'
        grind)
  · apply Lattice.one_axis hQ
    intro i
    exact plane_bound (a-u.x*i) (b-v.x*i)
      (fun j k => slab u a r ⟨i,j,k⟩ && slab v b h ⟨i,j,k⟩)
      hu hv hr hh hd hd1 hy (by
        intro j k hp
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hp
        apply decide_eq_true
        have h₁' := slab_abs h₁
        have h₂' := slab_abs h₂
        simp only [proj] at h₁' h₂'
        grind)

end Plank.GeneralLattice
