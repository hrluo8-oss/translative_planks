module
public import Plank.Offset

/-! # A lattice box and shifts of finitely supported functions -/
@[expose] public section
namespace Plank.Lattice

abbrev Z := Vec3 Int

def add (x b : Z) : Z := ⟨x.x+b.x, x.y+b.y, x.z+b.z⟩

/-- All integers from -2Q to 2Q, starting with zero. -/
def axis (Q : Nat) : List Int :=
  0 :: ((List.range (2*Q)).map (fun i : Nat => (i:Int)+1) ++
    (List.range (2*Q)).map (fun i : Nat => -((i:Int)+1)))

def box (Q : Nat) : List Z :=
  (axis Q).flatMap fun i => (axis Q).flatMap fun j =>
    (axis Q).map fun k => ⟨i,j,k⟩

def tent (Q : Nat) (i : Int) : Rat := ↑(Q - i.natAbs)

def wt (Q : Nat) (x : Z) : Rat := tent Q x.x * tent Q x.y * tent Q x.z

theorem length_axis (Q : Nat) : (axis Q).length = 4*Q + 1 := by
  simp only [axis, List.length_cons, List.length_append, List.length_map, List.length_range]
  omega

theorem mem_axis {Q : Nat} {x : Int} : x ∈ axis Q ↔ x.natAbs ≤ 2*Q := by
  simp only [axis, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl|⟨i,hi,hi'⟩|⟨i,hi,hi'⟩) <;> omega
  · intro h
    rcases Int.lt_trichotomy x 0 with hn|hz|hp
    · exact .inr (.inr ⟨x.natAbs - 1, by omega, by omega⟩)
    · exact .inl hz
    · exact .inr (.inl ⟨x.natAbs - 1, by omega, by omega⟩)

theorem axis_nodup (Q : Nat) : (axis Q).Nodup := by
  unfold axis List.Nodup
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    simp only [List.mem_append,List.mem_map] at hx
    rcases hx with ⟨i,hi,he⟩ | ⟨i,hi,he⟩ <;> omega
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range),
      List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range),?_⟩
    · intro i j h
      omega
    · intro i j h
      omega
    · intro i hi j hj
      obtain ⟨u,_,hu⟩ := List.mem_map.mp hi
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hj
      omega

theorem mem_box {Q : Nat} {x : Z} : x ∈ box Q ↔
    x.x.natAbs ≤ 2*Q ∧ x.y.natAbs ≤ 2*Q ∧ x.z.natAbs ≤ 2*Q := by
  obtain ⟨i,j,k⟩ := x
  simp [box,mem_axis]
  grind

end Plank.Lattice
