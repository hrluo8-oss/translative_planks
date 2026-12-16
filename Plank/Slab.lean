module
public import Plank.Lattice

/-!
# Half-open planks on the integer lattice

Offsets and half-widths are in lattice units. A half-open interval can be
partitioned into adjacent translates without counting endpoints twice.
-/
@[expose] public section
namespace Plank.Lattice

def proj (u : Vec3 Rat) (x : Z) : Rat :=
  u.x * x.x + u.y * x.y + u.z * x.z

def slab (u : Vec3 Rat) (a r : Rat) (x : Z) : Bool :=
  decide (a-r ≤ proj u x ∧ proj u x < a+r)

theorem proj_add (u : Vec3 Rat) (x b : Z) :
    proj u (add x b) = proj u x + proj u b := by
  simp only [proj, add, Rat.intCast_add]
  grind

theorem slab_add (u : Vec3 Rat) (a r : Rat) (x b : Z) :
    slab u a r (add x b) = slab u (a - proj u b) r x := by
  apply Bool.eq_iff_iff.mpr
  simp only [slab, decide_eq_true_eq, proj_add]
  grind

theorem slab_mono {u : Vec3 Rat} {a r h : Rat} {x : Z} (hrh : r ≤ h)
    (h₀ : slab u a r x = true) : slab u a h x = true := by
  simp only [slab, decide_eq_true_eq] at h₀ ⊢
  grind

theorem slab_abs {u : Vec3 Rat} {a r : Rat} {x : Z} (h : slab u a r x = true) :
    (proj u x - a).abs ≤ r := by
  have hh := of_decide_eq_true h
  rcases Rat.le_total (a := 0) (b := proj u x - a) with hs | hs
  · rw [Rat.abs_of_nonneg hs]
    grind
  · rw [Rat.abs_of_nonpos hs]
    grind

end Plank.Lattice
