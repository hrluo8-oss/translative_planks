module
public import Plank.Tent
public import Plank.Replication

/-!
# A point list realizing the lattice mass

The triangular weights are already integers. Taking each lattice point
with its prescribed multiplicity gives a common list of length Q⁶ for
every test function, including those depending on the offsets.
-/
@[expose] public section
namespace Plank.Lattice

structure Cloud (Q : Nat) where
  points : List Z
  subset : ∀ x ∈ points, x ∈ box Q
  size : (points.length : Rat) = (Q : Rat)^6
  sum : ∀ f : Z → Rat, (points.map f).sum = ((box Q).map fun x => wt Q x * f x).sum

namespace Cloud

private theorem multiplicity (Q : Nat) (x : Z) :
    ∃ m : Nat, ((1 : Nat) : Rat) * wt Q x = (m : Rat) := by
  refine ⟨(Q - x.x.natAbs) * (Q - x.y.natAbs) * (Q - x.z.natAbs), ?_⟩
  simp only [wt, tent, Rat.natCast_mul, Rat.natCast_ofNat, Rat.one_mul]

private theorem sum_one (xs : List Z) :
    (xs.map fun _ => (1 : Rat)).sum = (xs.length : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add]
    grind

theorem exists_cloud (Q : Nat) : Nonempty (Cloud Q) := by
  obtain ⟨xs,hs,he⟩ := Replication.replicate_weights (box Q) (wt Q) (D := 1)
    (fun x _ => wt_nonneg Q x) (fun x _ => multiplicity Q x)
  have hlen := he (fun _ => 1)
  rw [sum_one, Sampling.weighted_const, wt_sum] at hlen
  refine ⟨xs, fun x hx => (hs x hx).1, ?_, ?_⟩
  · simpa only [Rat.natCast_ofNat, Rat.one_mul] using hlen
  intro f
  simpa only [Rat.natCast_ofNat, Rat.one_mul, Sampling.weighted] using he f

theorem nonempty {Q : Nat} (c : Cloud Q) (hQ : 0 < Q) : c.points ≠ [] := by
  have h : (0 : Rat) < c.points.length := by
    rw [c.size]
    exact Rat.pow_pos (Rat.natCast_pos.mpr hQ)
  exact List.ne_nil_of_length_pos (Rat.natCast_pos.mp h)

end Cloud
end Plank.Lattice
