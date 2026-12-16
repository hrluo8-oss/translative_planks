module
public import Plank.Slab
public import Plank.Slice

/-!
# Counting slab incidences in a three-dimensional integer box

Each column of a slab contains at most 5r points. For a pair of slabs,
freeze the unused horizontal coordinate, then apply the two-dimensional
determinant bound with the narrower slab first.
-/
@[expose] public section
namespace Plank.Lattice

private theorem sum_add (xs : List Int) (f g : Int → Nat) :
    (xs.map fun i => f i + g i).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem swap_sum (xs ys : List Int) (f : Int → Int → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_add ys (f x) (fun y => (xs.map fun x => f x y).sum)]

private theorem one_axis {Q : Nat} (hQ : 0 < Q) {f : Int → Nat} {t : Rat}
    (hf : ∀ i, (f i : Rat) ≤ t) :
    (((axis Q).map f).sum : Rat) ≤ 5 * (Q : Rat) * t := by
  have hpos : 0 ≤ t := Rat.le_trans Rat.natCast_nonneg (hf 0)
  have hn := Rat.natCast_le_natCast.mpr (show (axis Q).length ≤ 5*Q by rw [length_axis]; omega)
  rw [Rat.natCast_mul, Rat.natCast_ofNat] at hn
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hn hpos)
  generalize axis Q = xs
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Rat.natCast_ofNat, Rat.zero_mul]; exact Rat.le_refl
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    have := hf i
    grind

theorem box_count {Q : Nat} (p : Z → Bool) :
    (box Q).countP p = ((axis Q).map fun i => ((axis Q).map fun j =>
      (axis Q).countP (fun k => p ⟨i,j,k⟩)).sum).sum := by
  simp only [box, List.countP_flatMap, Function.comp_def, List.countP_map]

private theorem col_bound {Q : Nat} {u : Vec3 Rat} {a r : Rat} (i j : Int)
    (hu : 1/2 ≤ u.z) (hr : 1 ≤ r) :
    ((axis Q).countP (fun k => slab u a r ⟨i,j,k⟩) : Rat) ≤ 5*r := by
  rw [List.countP_eq_length_filter]
  apply Rat.le_trans (b := 1 + 4*r) _ (by grind)
  apply Slice.length_le_of_diameter (List.filter_sublist.nodup (axis_nodup _)) (by grind)
  intro k hk l hl hle
  have h₁ := of_decide_eq_true (List.mem_filter.mp hk).2
  have h₂ := of_decide_eq_true (List.mem_filter.mp hl).2
  have h₃ := Rat.intCast_le_intCast.mpr hle
  have h₄ := Rat.mul_le_mul_of_nonneg_right hu (show 0 ≤ (k : Rat) - (l : Rat) by grind)
  simp only [proj] at h₁ h₂
  grind

/-- A single half-open plank hits at most 125 Q² r lattice points. -/
theorem single_count (a : Rat) {Q : Nat} {u : Vec3 Rat} {r : Rat}
    (hQ : 0 < Q) (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).countP (slab u a r) : Rat) ≤ 125 * (Q : Rat)^2 * r := by
  rw [box_count]
  apply Rat.le_trans (b := 5 * (Q:Rat) * (5 * Q * (5*r))) _ (by grind)
  apply one_axis hQ
  intro i
  exact one_axis hQ (fun j => col_bound i j hu.1 hr)

private theorem slice_formula (xs : List Int) (f : Int → Int → Bool) :
    (xs.map fun i => xs.countP (f i)).sum = Slice.count xs xs f := by
  simp only [Slice.count,List.countP_flatMap,Function.comp_def,List.countP_map]

private theorem plane_bound {Q : Nat} {r h d ux uz vx vz : Rat}
    (a b : Rat) (f : Int → Int → Bool)
    (hu : 1/2 ≤ uz ∧ uz ≤ 1) (hv : 1/2 ≤ vz ∧ vz ≤ 1)
    (hr : 1 ≤ r) (hh : r ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (ux*vz-uz*vx).abs)
    (hf : ∀ x z, f x z = true → Slice.good ux uz vx vz a b r h x z = true) :
    (((axis Q).map fun i => (axis Q).countP (f i)).sum : Rat) ≤ 25 * r * h / d := by
  rw [slice_formula]
  have hle : Slice.count (axis Q) (axis Q) f ≤
      Slice.count (axis Q) (axis Q) (Slice.good ux uz vx vz a b r h) :=
    List.countP_mono_left (fun x _ hx => hf x.1 x.2 hx)
  have hb := Slice.count_le (axis_nodup Q) (axis_nodup Q)
    (a := a) (b := b) (show 0 ≤ r by grind) (show 0 ≤ h by grind) hu hv hd hdet
  apply Rat.le_trans (Rat.le_trans (Rat.natCast_le_natCast.mpr hle) hb)
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  have hh' := Rat.mul_le_mul_of_nonneg_right (show d + 2*(r+h) ≤ 5*h by grind)
    (show 0 ≤ 1 + 4*r by grind)
  have hr' := Rat.mul_le_mul_of_nonneg_left (show 1 + 4*r ≤ 5*r by grind) (show 0 ≤ 5*h by grind)
  have he := Rat.div_mul_cancel (a := 2*(r+h)) (Rat.ne_of_gt hd)
  have hmul := congrArg (fun t : Rat => t * (1 + 4*r)) he
  grind

private theorem pair_ordered (a b : Rat) {Q : Nat} {u v : Vec3 Rat} {r h d : Rat}
    (hQ : 0 < Q) (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1)
    (hr : 1 ≤ r) (hh : r ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).countP (fun x => slab u a r x && slab v b h x) : Rat) ≤
      125 * (Q : Rat) * r * h / d := by
  rw [box_count]
  apply Rat.le_trans (b := 5*(Q:Rat)*(25*r*h/d)) _ (by grind)
  rcases hdet with hx|hy
  · rw [swap_sum (axis Q) (axis Q) (fun i j =>
      (axis Q).countP (fun k => slab u a r ⟨i,j,k⟩ && slab v b h ⟨i,j,k⟩))]
    apply one_axis hQ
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
  · apply one_axis hQ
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

private theorem flip_det (a b c e : Rat) : (a*e-b*c).abs = (c*b-e*a).abs := by
  rw [show c*b-e*a = -(a*e-b*c) by grind, Rat.abs_neg]

/-- Two half-open planks meet in at most 125 Q r h / d lattice points,
where d is a positive lower bound on either vertical determinant. -/
theorem pair_count (a b : Rat) {Q : Nat} {u v : Vec3 Rat} {r h d : Rat}
    (hQ : 0 < Q) (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).countP (fun x => slab u a r x && slab v b h x) : Rat) ≤
      125 * (Q : Rat) * r * h / d := by
  rcases Rat.le_total (a := r) (b := h) with hle | hle
  · exact pair_ordered a b hQ hu hv hr hle hd hd1 hdet
  · rw [flip_det u.x u.z v.x v.z, flip_det u.y u.z v.y v.z] at hdet
    have hh' := pair_ordered b a hQ hv hu hh hle hd hd1 hdet
    rw [show (fun x => slab u a r x && slab v b h x) =
        (fun x => slab v b h x && slab u a r x) from funext (fun _ => Bool.and_comm _ _)]
    rw [show 125 * (Q : Rat) * r * h = 125 * (Q : Rat) * h * r by grind]
    exact hh'

end Plank.Lattice
