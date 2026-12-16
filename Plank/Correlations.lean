module
public import Plank.Masses
public import Plank.Tent
public import Plank.BoxCount
public import Plank.Cancel

/-!
# Weighted incidence and correlation estimates on a lattice box

All widths and shifts are measured in lattice units. We work with sums
before dividing by the total weight Q⁶. Only the last estimate needs
cancellation between the narrow and wide planks.
-/
@[expose] public section
namespace Plank.Lattice
open Replacement

variable {J Q : Nat} {u v : Vec3 Rat} {r d : Rat}

private theorem Ipos (b : Bool) : 0 ≤ I b := by
  unfold I; split <;> grind

private theorem wt_dom (Q : Nat) (f g : Z → Rat)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≤ g x) {M : Rat}
    (hb : ((box Q).map g).sum ≤ M) :
    ((box Q).map fun x => wt Q x * f x).sum ≤ (Q:Rat)^3 * M := by
  apply Rat.le_trans (sum_dom (box Q) _ g ((Q:Rat)^3) ?_)
  · exact Rat.mul_le_mul_of_nonneg_left hb (Rat.pow_nonneg Rat.natCast_nonneg)
  intro x
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h x) (wt_nonneg Q x))
    (Rat.mul_le_mul_of_nonneg_right (wt_le Q x) (hg x))

theorem slab_mass (a : Rat) (hQ : 0 < Q)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).map fun x => wt Q x * I (slab u a r x)).sum ≤ 125*(Q:Rat)^5*r := by
  have hh := single_count a hQ hu hr
  rw [← incidence_sum] at hh
  apply Rat.le_trans (wt_dom Q _ _ (fun x => Ipos _) (fun _ => Rat.le_refl) hh)
  grind

theorem wide_mass (a : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).map fun x => wt Q x * I (slab u a ((J:Rat)*r) x)).sum ≤
      125*(Q:Rat)^5*((J:Rat)*r) :=
  slab_mass a hQ hu (base_radius hJ hr)

theorem value_mass (a : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).map fun x => wt Q x * (value J u a r x).abs).sum ≤ 250*(Q:Rat)^5*r := by
  have hh (p : Rat) (hp : 1 ≤ p) :
      ((box Q).map fun x => I (slab u a p x) * wt Q x).sum ≤ 125*(Q:Rat)^5*p := by
    simpa only [Rat.mul_comm (wt Q _)] using slab_mass a hQ hu hp
  have hw : ((box Q).map fun x => I (slab u a ((J:Rat)*r) x) * wt Q x).sum ≤
      (J:Rat) * (125*(Q:Rat)^5*r) := Rat.le_trans (hh _ (base_radius hJ hr)) (by grind)
  have hb := abs_sum_le (box Q) a (wt Q) hJ (wt_nonneg Q) (hh _ hr) hw
  simp only [Rat.mul_comm (wt Q _)]
  exact Rat.le_trans hb (by grind)

theorem overlap_diag (a b : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).map fun x => wt Q x * ((value J u a r x).abs *
      (if slab v b ((J:Rat)*r) x then 2 else 0))).sum ≤ 500*(Q:Rat)^5*r := by
  have hh := value_mass a hQ hJ hu hr
  apply Rat.le_trans (sum_dom (box Q) _ (fun x => wt Q x * (value J u a r x).abs) 2 ?_)
  · have := Rat.mul_le_mul_of_nonneg_left hh (show (0:Rat) ≤ 2 by grind)
    grind
  intro x
  have := Rat.mul_nonneg (wt_nonneg Q x) (Rat.abs_nonneg (x:=value J u a r x))
  split <;> grind

theorem corr_diag (a b : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hr : 1 ≤ r) :
    ((box Q).map fun x => wt Q x * (value J u a r x * value J v b r x)).sum ≤
      250*(Q:Rat)^5*r := by
  apply Rat.le_trans (sum_dom (box Q) _ (fun x => wt Q x * (value J u a r x).abs) 1 ?_)
  · rw [Rat.one_mul]; exact value_mass a hQ hJ hu hr
  intro x
  rw [Rat.one_mul]
  exact Rat.mul_le_mul_of_nonneg_left (abs_times_le (value_abs_le_one hJ v b r x)) (wt_nonneg Q x)

/-- Before multiplying by the tent weight, the mass of one signed
contribution on an arbitrary second plank. -/
theorem mixed_sum (a b : Rat) {w : Rat} (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1) (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).map fun x => (value J u a r x).abs * I (slab v b w x)).sum ≤
      250*(Q:Rat)*r*w/d := by
  have aux (p : Rat) (hp : 1 ≤ p) :
      ((box Q).map fun x => I (slab u a p x) * I (slab v b w x)).sum ≤
        125*(Q:Rat)*p*w/d := by
    rw [intersection_sum]
    exact pair_count a b hQ hu hv hp hw hd hd1 hdet
  apply Rat.le_trans (abs_sum_le (box Q) a (fun x => I (slab v b w x))
    hJ (fun _ => Ipos _) (aux r hr) ?_)
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind
  apply Rat.le_trans (aux _ (base_radius hJ hr))
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.mul_assoc (J:Rat) _ d, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  grind

theorem overlap_det (a b : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1) (hr : 1 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).map fun x => wt Q x * ((value J u a r x).abs *
      (if slab v b ((J:Rat)*r) x then 2 else 0))).sum ≤
        500*(Q:Rat)^4*r*((J:Rat)*r)/d := by
  have hh := mixed_sum a b hQ hJ hu hv hr (base_radius hJ hr) hd hd1 hdet
  have hm := Rat.mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(Q:Rat)^3 from
    Rat.mul_nonneg (by grind) (Rat.pow_nonneg Rat.natCast_nonneg))
  apply Rat.le_trans (sum_dom (box Q) _ (fun x => (value J u a r x).abs *
    I (slab v b ((J:Rat)*r) x)) (2*(Q:Rat)^3) ?_)
  · apply Rat.le_trans hm
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind
  intro x
  have := Rat.mul_le_mul_of_nonneg_right (wt_le Q x) (Rat.abs_nonneg (x:=value J u a r x))
  unfold I
  split <;> grind

/-- The unsigned bound on the product of the two contributions is useful
for nearly parallel directions. -/
theorem unsigned_bound (a b : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1) (hr : 1 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs) :
    ((box Q).map fun x => wt Q x * (value J u a r x * value J v b r x)).sum ≤
      500*(Q:Rat)^4*r^2/d := by
  have aux (p : Rat) (hp : 1 ≤ p) :
      ((box Q).map fun x => I (slab v b p x) * (value J u a r x).abs).sum ≤
        250*(Q:Rat)*r*p/d := by
    simpa only [Rat.mul_comm (I _)] using mixed_sum a b hQ hJ hu hv hr hp hd hd1 hdet
  have hw : ((box Q).map fun x => I (slab v b ((J:Rat)*r) x) * (value J u a r x).abs).sum ≤
      (J:Rat) * (250*(Q:Rat)*r*r/d) := by
    apply Rat.le_trans (aux _ (base_radius hJ hr))
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.mul_assoc (J:Rat) _ d, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind
  have h := abs_sum_le (box Q) b (fun x => (value J u a r x).abs) hJ
    (fun _ => Rat.abs_nonneg) (aux r hr) hw
  apply Rat.le_trans (wt_dom Q _ _ (fun x => Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg)
    (fun x => ?_) h)
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.mul_assoc, Rat.mul_assoc 2, Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind
  rw [Rat.mul_comm (value J u a r x)]
  exact le_abs_times_abs _ _

private theorem shift_mem {i : Int} {y : Rat} (hi : (i:Rat).abs ≤ y)
    (hy : y ≤ (Q:Rat)) : i.natAbs ≤ Q := by
  apply Rat.natCast_le_natCast.mp
  have h := Rat.le_trans hi hy
  rw [← Rat.intCast_natCast]
  by_cases hs : 0 ≤ i
  · rw [Int.natAbs_of_nonneg hs]
    rwa [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr hs)] at h
  · have hn : i ≤ 0 := by omega
    rw [Int.ofNat_natAbs_of_nonpos hn, Rat.intCast_neg]
    rwa [Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr hn)] at h

private theorem bound_of_shifts {q w r d : Rat} (hd : 0 < d) :
    3*q^2*(w/d)*(250*q*r*r/d) ≤ 750*q^3*r^2*w/d^2 := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hd))]
  calc
    _ = 3*q^2*((w/d)*d)*((250*q*r*r/d)*d) := by grind
    _ ≤ _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.div_mul_cancel (Rat.ne_of_gt hd)]; grind

private theorem bound_of_near {q w r d : Rat} (hq : 0 ≤ q) (hd : 0 < d) (hh : q*d ≤ w) :
    500*q^4*r^2/d ≤ 750*q^3*r^2*w/d^2 := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) hd)
  have hnn : 0 ≤ q^3*r^2 := Rat.mul_nonneg (Rat.pow_nonneg hq)
    (Lean.Grind.OrderedRing.sq_nonneg (a:=r))
  have hmul := Rat.mul_nonneg hq (Rat.le_of_lt hd)
  have hscale := Rat.mul_le_mul_of_nonneg_left (show 500*q*d ≤ 750*w by grind) hnn
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos hd))]
  calc
    _ = ((500*q^4*r^2/d)*d)*d := by grind
    _ ≤ _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]; grind

/-- Each shift preserves the contribution of u and translates the projection
onto v. If the necessary shift exceeds the available margin, the unsigned
bound already suffices. -/
theorem corr_det (a b : Rat) (hQ : 0 < Q) (hJ : 0 < J)
    (hu : 1/2 ≤ u.z ∧ u.z ≤ 1) (hv : 1/2 ≤ v.z ∧ v.z ≤ 1) (hr : 1 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdet : d ≤ (u.x*v.z-u.z*v.x).abs ∨ d ≤ (u.y*v.z-u.z*v.y).abs)
    (shifts : (J:Rat)*r ≤ (Q:Rat)*d → ∀ i : Fin J, ∃ h : Z,
      proj v h = ((J:Rat)-1-2*(i.val:Rat))*r ∧ proj u h = 0 ∧
      (h.x:Rat).abs ≤ (J:Rat)*r/d ∧ (h.y:Rat).abs ≤ (J:Rat)*r/d ∧
      (h.z:Rat).abs ≤ (J:Rat)*r/d) :
    ((box Q).map fun x => wt Q x * (value J u a r x * value J v b r x)).sum ≤
      750*(Q:Rat)^3*r^2*((J:Rat)*r)/d^2 := by
  rcases Rat.le_total (a:=(Q:Rat)*d) (b:=(J:Rat)*r) with hnear | hfar
  · exact Rat.le_trans (unsigned_bound a b hQ hJ hu hv hr hd hd1 hdet)
      (bound_of_near Rat.natCast_nonneg hd hnear)
  have ht : 0 ≤ (J:Rat)*r/d := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have htQ : (J:Rat)*r/d ≤ (Q:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  have hb (i : Fin J) : ∃ h : Z,
      proj v h = ((J:Rat)-1-2*(i.val:Rat))*r ∧
      (∀ x, value J u a r (add x h) = value J u a r x) ∧
      (h.x.natAbs ≤ Q ∧ h.y.natAbs ≤ Q ∧ h.z.natAbs ≤ Q) ∧
      (h.x:Rat).abs ≤ (J:Rat)*r/d ∧ (h.y:Rat).abs ≤ (J:Rat)*r/d ∧
      (h.z:Rat).abs ≤ (J:Rat)*r/d := by
    obtain ⟨h,hv',hu',hx,hy,hz⟩ := shifts hfar i
    refine ⟨h,hv',?_,⟨shift_mem hx htQ,shift_mem hy htQ,shift_mem hz htQ⟩,hx,hy,hz⟩
    intro x
    simp only [value, slab_add, hu', show a-0=a by grind]
  have h := cancel (b:=b) hJ (show 0 ≤ r by grind) ht hb
    (fun b' => mixed_sum a b' hQ hJ hu hv hr hr hd hd1 hdet)
  have aux (t : Rat) : t ≤ t.abs := by
    rcases Rat.le_total (a:=0) (b:=t) with ht | ht
    · rw [Rat.abs_of_nonneg ht]; exact Rat.le_refl
    · rw [Rat.abs_of_nonpos ht]; grind
  exact Rat.le_trans (aux _) (Rat.le_trans h (bound_of_shifts hd))

end Plank.Lattice
