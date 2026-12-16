module
public import Plank.Cells

/-!
# Inner volume by equal cubes

Use half-open cubes of side 1/M in the product of n copies of real
d-space. A finite list of distinct cubes contained in a set gives a
lower bound for its volume. Take the supremum over all such lists and
all positive integer meshes M.
-/
@[expose] public section
noncomputable section
namespace Plank.Annulus
variable {d n : ℕ}

def domain (d n : ℕ) : Set (Fin n → Fin d → ℝ) :=
  {y | ∀ i, 1/4 < sqLen (y i) ∧ sqLen (y i) < 1}

def cube (M : ℕ) (z : Fin n → Fin d → ℤ) (y : Fin n → Fin d → ℝ) : Prop :=
  ∀ i, cell M (z i) (y i)

def contents (S : Set (Fin n → Fin d → ℝ)) : Set ℝ :=
  {b | ∃ (M : ℕ) (L : List (Fin n → Fin d → ℤ)), 0 < M ∧ L.Nodup ∧
    (∀ z ∈ L, ∀ y, cube M z y → y ∈ S) ∧ b = (L.length : ℝ) / (M : ℝ)^(d*n)}

def vol (S : Set (Fin n → Fin d → ℝ)) : ℝ := sSup (contents S)

end Plank.Annulus
end
