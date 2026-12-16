module
public import Plank.Slab
public import Plank.Tent
public import Plank.Translation
import all Plank.Translation

/-!
# A half-open plank as the union of adjacent translates

The cumulative sum over points below a given height has increments equal
to the masses of half-open planks. Thus no general-position assumption is
needed, even when a boundary passes through several lattice points.
-/

@[expose] public section

namespace Plank.Lattice
open Plank.Replacement Plank.Translation

private theorem telescope (f : Nat → Rat) (z C : Rat) (J : Nat)
    (h : ∀ i < J, (z - (f (i+1) - f i)).abs ≤ C) :
    ((J:Rat)*z - (f J - f 0)).abs ≤ (J:Rat)*C := by
  induction J with
  | zero =>
    simp only [Rat.natCast_ofNat, Rat.zero_mul, Rat.sub_self, Rat.abs_zero]
    exact Rat.le_refl
  | succ J ih =>
    have h₁ := abs_parts (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h₂ := abs_parts (h J (Nat.lt_succ_self _))
    rw [Rat.natCast_add, Rat.natCast_ofNat]
    rcases Rat.le_total (a := 0) (b := ((J:Rat)+1)*z - (f (J+1) - f 0)) with hp|hp
    · rw [Rat.abs_of_nonneg hp]; grind
    · rw [Rat.abs_of_nonpos hp]; grind

private theorem scale_cancel {m : Nat} (hm : 0 < m) {x y C : Rat}
    (h : ((m:Rat) * x - y).abs ≤ (m:Rat) * C) :
    (x - 1/(m:Rat) * y).abs ≤ C := by
  have hp := Rat.natCast_pos.mpr hm
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [← abs_scale _ _ (Rat.le_of_lt hp)]
  have he : (m:Rat) * (x - 1/(m:Rat) * y) = (m:Rat)*x - y := by
    have := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hp)
    grind
  rw [he]
  exact h

private theorem half_open {a r x : Rat} (hr : 0 ≤ r) :
    I (decide (x < a+r)) - I (decide (x < a-r)) =
      I (decide (a-r ≤ x ∧ x < a+r)) := by
  simp only [I, decide_eq_true_eq]
  split <;> split <;> split <;> grind

private def cum (Q : Nat) (F : Z → Rat) (v : Vec3 Rat) (a : Rat) : Rat :=
  ((box Q).map fun x => wt Q x * (F x * I (decide (proj v x < a)))).sum

private def cross (Q : Nat) (F : Z → Rat) (v : Vec3 Rat) (b r : Rat) : Rat :=
  ((box Q).map fun x => wt Q x * (F x * I (slab v b r x))).sum

private theorem cum_sub (Q : Nat) (F : Z → Rat) (v : Vec3 Rat) (b : Rat)
    {r : Rat} (hr : 0 ≤ r) :
    cum Q F v (b+r) - cum Q F v (b-r) = cross Q F v b r := by
  unfold cum cross
  apply sum_diff
  intro x _
  unfold slab
  have := half_open (a := b) (x := proj v x) hr
  grind

private theorem scaled_cross (J Q : Nat) (F : Z → Rat) (v : Vec3 Rat) (b r : Rat) :
    cross Q F v b r - 1/(J:Rat) * cross Q F v b (J*r) =
      ((box Q).map fun x => wt Q x * (F x * (I (slab v b r x) -
        (1/(J:Rat)) * I (slab v b (J*r) x)))).sum := by
  unfold cross
  rw [← sum_scale]
  apply sum_diff
  intro x _
  grind

/-- A comparison with each narrow translate implies the same comparison
with the average of all the translates, an exact multiple of the wide plank. -/
theorem average_translates {J Q : Nat} {F : Z → Rat} {v : Vec3 Rat} {b r B : Rat}
    (hJ : 0 < J) (hr : 0 ≤ r)
    (h : ∀ i : Fin J,
      (((box Q).map fun x => wt Q x * (F x * I (slab v b r x))).sum -
       ((box Q).map fun x => wt Q x * (F x * I
         (slab v (b - ((J:Rat)-1-2*(i.val:Rat))*r) r x))).sum).abs ≤ B) :
    ((box Q).map fun x => wt Q x * (F x * (I (slab v b r x) -
      (1/(J:Rat)) * I (slab v b (J*r) x)))).sum.abs ≤ B := by
  let f := fun i : Nat => cum Q F v (b-(J:Rat)*r + 2*i*r)
  have hfull : f J - f 0 = cross Q F v b (J*r) := by
    dsimp only [f]
    rw [show b-(J:Rat)*r+2*J*r = b+J*r by grind,
      show b-(J:Rat)*r+2*(↑(0:Nat) : Rat)*r = b-J*r by grind]
    exact cum_sub Q F v b (Rat.mul_nonneg Rat.natCast_nonneg hr)
  have hstep (i : Nat) (hi : i < J) :
      (cross Q F v b r - (f (i+1) - f i)).abs ≤ B := by
    let a := b - ((J:Rat)-1-2*(i:Rat))*r
    have h₁ : f (i+1) = cum Q F v (a+r) := by
      dsimp only [f,a]
      rw [Rat.natCast_add]
      congr 1
      grind
    have h₂ : f i = cum Q F v (a-r) := by
      dsimp only [f,a]
      congr 1
      grind
    rw [h₁,h₂,cum_sub Q F v a hr]
    exact h ⟨i,hi⟩
  have hsum := telescope f _ _ J hstep
  rw [hfull] at hsum
  rw [← scaled_cross]
  exact scale_cancel hJ hsum

private theorem one_trans {Q : Nat} {F : Z → Rat} {v : Vec3 Rat} {b r C L : Rat}
    (h : Z) (hinv : ∀ x, F (add x h) = F x)
    (hreindex : ∀ f : Z → Rat, (∀ x, wt Q x = 0 → f x = 0) →
      ((box Q).map fun x => f (add x h)).sum = ((box Q).map f).sum)
    (hL : 0 ≤ L) (hlip : ∀ x, (wt Q (add x h) - wt Q x).abs ≤ L)
    (hmass : ∀ b' : Rat, ((box Q).map fun x => (F x).abs * I (slab v b' r x)).sum ≤ C) :
    (cross Q F v b r - cross Q F v (b - proj v h) r).abs ≤ L*C := by
  let hit := fun x => slab v (b - proj v h) r x
  have he : cross Q F v b r - cross Q F v (b - proj v h) r =
      ((box Q).map fun x => (wt Q (add x h) - wt Q x) * F x * I (hit x)).sum := by
    unfold cross
    rw [← hreindex (fun x => wt Q x * (F x * I (slab v b r x)))
      (fun x hz => by rw [hz, Rat.zero_mul])]
    apply sum_diff
    intro x _
    unfold hit
    rw [hinv x, slab_add]
    grind
  rw [he]
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (hmass (b - proj v h)) hL)
  apply sum_bound
  intro x _
  change ((wt Q (add x h) - wt Q x) * F x * I (hit x)).abs ≤ L * ((F x).abs * I (hit x))
  cases hit x with
  | false =>
    simp only [I, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero, Rat.abs_zero]
    exact Rat.le_refl
  | true =>
    simp only [I, ↓reduceIte, Rat.mul_one, abs_mul]
    exact Rat.mul_le_mul_of_nonneg_right (hlip x) Rat.abs_nonneg

/-- If suitable lattice shifts preserve F and translate the second projection,
the error comes only from changing the tent weight. The estimate needs
no regularity of F beyond invariance under the chosen shifts. -/
theorem cancel {J Q : Nat} {v : Vec3 Rat} {b r t C : Rat} {F : Z → Rat}
    (hJ : 0 < J) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (shifts : ∀ i : Fin J, ∃ h : Z,
      proj v h = ((J:Rat)-1-2*(i.val:Rat))*r ∧
      (∀ x, F (add x h) = F x) ∧
      (h.x.natAbs ≤ Q ∧ h.y.natAbs ≤ Q ∧ h.z.natAbs ≤ Q) ∧
      (h.x:Rat).abs ≤ t ∧ (h.y:Rat).abs ≤ t ∧ (h.z:Rat).abs ≤ t)
    (mass : ∀ b' : Rat, ((box Q).map fun x => (F x).abs * I (slab v b' r x)).sum ≤ C) :
    ((box Q).map fun x => wt Q x * (F x * (I (slab v b r x) -
      (1/(J:Rat)) * I (slab v b (J*r) x)))).sum.abs ≤ 3*(Q:Rat)^2*t*C := by
  apply average_translates hJ hr
  intro i
  obtain ⟨h,hh,hF,hbox,hx,hy,hz⟩ := shifts i
  rw [← hh]
  have hL : 0 ≤ 3*(Q:Rat)^2*t :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.pow_nonneg Rat.natCast_nonneg)) ht
  exact one_trans h hF (reindex Q h hbox) hL (fun x => wt_lipschitz Q x h hx hy hz) mass

end Plank.Lattice
