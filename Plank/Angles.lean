module
public import Plank.Shift
import all Plank.Shift

/-!
# Measuring the separation of two rational normals

We scale each normal so that its coordinates lie in [-1,1] and some
coordinate equals 1. The largest absolute two-by-two minor is symmetric
in the two normals. If we insist that one of the coordinates be a fixed
unit coordinate of the first normal, we lose a factor of at most two.
-/

@[expose] public section
namespace Plank.Atlas
variable {d : Nat}

def Good (u : Fin d → Rat) : Prop :=
  (∀ j, -1 ≤ u j ∧ u j ≤ 1) ∧ ∃ p, u p = 1

abbrev plane (u : Fin d → Rat) (p j : Fin d) : Vec3 Rat := ⟨u j, 0, u p⟩

def minors (N : Nat) (u v : Fin d → Rat) : List Rat :=
  (List.finRange d).flatMap fun p =>
    (List.finRange d).map fun j => 4*(N:Rat)*(u p*v j - u j*v p).abs

/-- The largest absolute minor times 4N, rounded up to 1 when smaller. -/
def dist (N : Nat) (u v : Fin d → Rat) : Rat := (minors N u v).foldr max 1

def sep (N : Nat) (u v : Fin d → Rat) : Rat := dist N u v / (8*(N:Rat))

private theorem bounds (xs : List Rat) :
    1 ≤ xs.foldr max 1 ∧ (∀ x ∈ xs, x ≤ xs.foldr max 1) ∧
      (xs.foldr max 1 = 1 ∨ xs.foldr max 1 ∈ xs) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, List.mem_cons, Rat.max_def]
    split <;> grind

theorem dist_ge (N : Nat) (u v : Fin d → Rat) : 1 ≤ dist N u v :=
  (bounds (minors N u v)).1

theorem minor_le (N : Nat) (u v : Fin d → Rat) (p j : Fin d) :
    4*(N:Rat)*(u p*v j - u j*v p).abs ≤ dist N u v := by
  apply (bounds (minors N u v)).2.1
  exact List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_finRange _,rfl⟩⟩

private theorem attained {N : Nat} {u v : Fin d → Rat} (h : 1 < dist N u v) :
    ∃ a b, dist N u v = 4*(N:Rat)*(u a*v b - u b*v a).abs := by
  rcases (bounds (minors N u v)).2.2 with h1 | hmem
  · exact ((Rat.ne_of_gt h) h1).elim
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hmem
  obtain ⟨b,_,hb⟩ := List.mem_map.mp ha
  exact ⟨a,b,hb.symm⟩

private theorem dist_swap_le (N : Nat) (u v : Fin d → Rat) : dist N u v ≤ dist N v u := by
  by_cases h : dist N u v ≤ 1
  · exact Rat.le_trans h (dist_ge N v u)
  obtain ⟨a,b,he⟩ := attained (Std.not_le.mp h)
  rw [he, Rat.mul_comm (u a), Rat.mul_comm (u b)]
  exact minor_le N v u b a

theorem dist_symm (N : Nat) (u v : Fin d → Rat) : dist N u v = dist N v u :=
  Rat.le_antisymm (dist_swap_le N u v) (dist_swap_le N v u)

private theorem abs_le_one {x : Rat} (hx : -1 ≤ x ∧ x ≤ 1) : x.abs ≤ 1 := by
  rcases Rat.le_total (a:=0) (b:=x) with h | h
  · rw [Rat.abs_of_nonneg h]; exact hx.2
  · rw [Rat.abs_of_nonpos h]; grind

private theorem mult_le {x y : Rat} (hx : -1 ≤ x ∧ x ≤ 1) :
    (x*y).abs ≤ y.abs := by
  rw [Shift.abs_mul]
  have h := Rat.mul_le_mul_of_nonneg_right (abs_le_one hx) (Rat.abs_nonneg (x:=y))
  rwa [Rat.one_mul] at h

private theorem abs_sub (x y : Rat) : (x-y).abs ≤ x.abs + y.abs := by
  have both (z : Rat) : z ≤ z.abs ∧ -z ≤ z.abs := by
    rcases Rat.le_total (a:=0) (b:=z) with h | h
    · rw [Rat.abs_of_nonneg h]; grind
    · rw [Rat.abs_of_nonpos h]; grind
  have hx := both x
  have hy := both y
  rcases Rat.le_total (a:=0) (b:=x-y) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

private theorem minor_bound {u v : Fin d → Rat} (hu : Good u) (hv : Good v) (a b : Fin d) :
    (u a*v b - u b*v a).abs ≤ 2 := by
  have h₁ := Rat.le_trans (mult_le (hu.1 a)) (abs_le_one (hv.1 b))
  have h₂ := Rat.le_trans (mult_le (hu.1 b)) (abs_le_one (hv.1 a))
  have h := abs_sub (u a*v b) (u b*v a)
  grind

private theorem pivot {u v : Fin d → Rat} (hu : Good u) (a b p : Fin d) (hp : u p = 1) :
    ∃ j, (u a*v b - u b*v a).abs ≤ 2*(u p*v j - u j*v p).abs := by
  let z (i : Fin d) := u p*v i - u i*v p
  have he : u a*v b - u b*v a = u a*z b - u b*z a := by
    unfold z
    rw [hp]
    grind
  have h₁ := mult_le (y:=z b) (hu.1 a)
  have h₂ := mult_le (y:=z a) (hu.1 b)
  have h := abs_sub (u a*z b) (u b*z a)
  rw [he]
  rcases Rat.le_total (a:=(z a).abs) (b:=(z b).abs) with hab | hab
  · refine ⟨b, ?_⟩
    change _ ≤ 2*(z b).abs
    grind
  · refine ⟨a, ?_⟩
    change _ ≤ 2*(z a).abs
    grind

/-- A minor using a unit coordinate of u captures half the maximum. -/
theorem good_minor {N : Nat} {u v : Fin d → Rat} (hu : Good u) (hv : Good v)
    (h : 1 < dist N u v) :
    ∃ p j, u p = 1 ∧ dist N u v ≤ 8*(N:Rat)*(u p*v j - u j*v p).abs ∧
      dist N u v ≤ 8*(N:Rat) := by
  obtain ⟨p,hp⟩ := hu.2
  obtain ⟨a,b,he⟩ := attained h
  obtain ⟨j,hj⟩ := pivot (v:=v) hu a b p hp
  have hn : 0 ≤ 4*(N:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have h₁ := Rat.mul_le_mul_of_nonneg_left hj hn
  have h₂ := Rat.mul_le_mul_of_nonneg_left (minor_bound hu hv a b) hn
  exact ⟨p,j,hp,by grind,by grind⟩

theorem sep_eq {N : Nat} (hN : 0 < N) (u v : Fin d → Rat) :
    8*(N:Rat)*sep N u v = dist N u v := by
  have hp : 0 < 8*(N:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr hN)
  rw [Rat.mul_comm, sep, Rat.div_mul_cancel (Rat.ne_of_gt hp)]

theorem sep_pos {N : Nat} (hN : 0 < N) (u v : Fin d → Rat) : 0 < sep N u v := by
  have hp : 0 < 8*(N:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr hN)
  rw [sep, Rat.div_def]
  have h := dist_ge N u v
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hp)

theorem plane_minor {N : Nat} {u v : Fin d → Rat} (hN : 0 < N)
    (hu : Good u) (hv : Good v) (h : 1 < dist N u v) :
    ∃ p j, u p = 1 ∧ j ≠ p ∧ sep N u v ≤ 1 ∧
      sep N u v ≤ ((plane u p j).x*(plane v p j).z - (plane u p j).z*(plane v p j).x).abs := by
  obtain ⟨p,j,hp,hj,hmax⟩ := good_minor hu hv h
  have hpos : 0 < 8*(N:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr hN)
  refine ⟨p,j,hp,?_,?_,?_⟩
  · intro he
    subst j
    rw [Rat.sub_self, Rat.abs_zero, Rat.mul_zero] at hj
    grind
  · apply Rat.le_of_mul_le_mul_left _ hpos
    rw [sep_eq hN, Rat.mul_one]
    exact hmax
  · apply Rat.le_of_mul_le_mul_left _ hpos
    rw [sep_eq hN, Rat.abs_sub_comm]
    exact hj

end Plank.Atlas
