module
public import Plank.AtlasInstance
public import Plank.AtlasScale
public import Plank.RawDraws
public import Plank.CapRow
public import Plank.LatticeCap

/-!
# Sampling from a dense subset of a spherical shell

The shell and its mesh are arbitrary. The sample consists of n independent
draws with replacement. We map to rational directions only after drawing,
so directions with the same slope retain their full multiplicity.
-/
@[expose] public section
namespace Plank.Atlas
open Lattice Product Scale
set_option exponentiation.threshold 2048

theorem sample {d M A s k : Nat} (hd : 3 ≤ d) (hk : k ≤ n s)
    (hM : n s ≤ M) (hscale : A*4 ≤ s) (xs : List (Fin d → Int))
    (hxs : xs.Sublist (Annulus.shell d M)) (hA : (2*M+1)^d ≤ A * xs.length)
    (m : Mesh s (xs.map direction)) (c : Cloud m.Q) :
    ∃ bad : (Fin k → Fin d → Int) → Bool,
      k^2 * (draws xs k).countP bad ≤ (draws xs k).length ∧
      ∀ z ∈ draws xs k, bad z = false →
        ∀ j : Fin k → Slot (n s), ∃ w ∈ tensor d c.points, ∀ i,
          m.hit (direction (z i)) (j i) w = false := by
  have hx : 0 < xs.length := by
    have ht := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos (2*M))) hA
    exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at ht; exact Nat.lt_irrefl _ ht)
  have hu : xs.map direction ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_map]; exact hx)
  have hg (u) (h : u ∈ xs.map direction) : Good u := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact direction_good (Nat.lt_of_lt_of_le (n_pos s) hM) (hxs.subset hz)
  have hC : (A:Rat)*4 ≤ (T s:Rat) := by
    have h : A*4 ≤ T s := Nat.le_trans hscale (Nat.le_trans (by omega) (T_ge s))
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h
  have hrow (u) (h : u ∈ xs.map direction) :=
    cap_row (s := s) (xs.map direction) (dist (n s) u) (dist_ge _ _) hC
      (lattice_cap hd (n_pos s) hM xs hxs hA u (hg u h))
  obtain ⟨bad,hb,ok⟩ := many_all_rows s (tensor d c.points) (xs.map direction)
    (dist (n s)) m.hit m.wide hu (dist_symm _) (dist_ge _) hrow
    (tensor_nonempty d (c.nonempty m.Q_pos))
    (fun u _ g _ => m.nested u g)
    (fun u h g _ => m.average c (hg u h) g)
    (fun u h g _ => m.mass c (hg u h) g)
    (fun u h v l g _ j _ => m.overlap c h l (hg u h) (hg v l) g j)
    (fun u h v l g _ j _ => m.correlation c h l (hg u h) (hg v l) g j)
  rw [draws_map_count, draws_length, List.length_map, ← draws_length] at hb
  obtain ⟨p,hp,extend⟩ := prefix_count xs hk hx _ hb
  refine ⟨p,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)) hp,?_⟩
  intro z hz hbad j
  obtain ⟨v,hv,hgood,he⟩ := extend z hz hbad
  have hdir : (fun i => direction (v i)) ∈ draws (xs.map direction) (n s) :=
    mem_draws.mpr fun i => List.mem_map.mpr ⟨v i, mem_draws.mp hv i,rfl⟩
  let j' : Fin (n s) → Slot (n s) := fun i => if h : i.val < k then j ⟨i.val,h⟩ else 0
  obtain ⟨w,hw,miss⟩ := ok _ hdir hgood j'
  refine ⟨w,hw,fun i => ?_⟩
  have e : j' (Fin.castLE hk i) = j i := by simp [j']
  simpa only [he i,e] using miss (Fin.castLE hk i)

end Plank.Atlas
