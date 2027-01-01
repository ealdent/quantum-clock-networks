import GowdyVolumeUVFrozenUnitGroup

/-! # Unitary group of a frozen oscillator -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase phase_add phase_star phase_cont)
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 850000

/-- The frozen spinor motion restricted to determinant-one labels. -/
def fixedLabel (g t : ℝ) : Labels ≃ Labels where
  toFun z := ⟨spinor g t z.val,spinor_det g t z⟩
  invFun z := ⟨spinor g (-t) z.val,spinor_det g (-t) z⟩
  left_inv z := Subtype.ext (spinor_inv g t z.val)
  right_inv z := Subtype.ext (by
    change spinor g t (spinor g (-t) z.val) = z.val
    rw [spinor_comp,add_neg_cancel,spinor_zero])

theorem fixedLabel_val (g t : ℝ) (z : Labels) :
    (fixedLabel g t z).val = spinor g t z.val := rfl

theorem fixedLabel_gram (g t : ℝ) (z w : Labels) :
    ⟪ray (fixedLabel g t z),ray (fixedLabel g t w)⟫_ℂ = ⟪ray z,ray w⟫_ℂ := by
  rw [ray_inner,ray_inner,fixedLabel_val,fixedLabel_val,spinor_pairing]

/-- The full complex Gram kernel fixes the vacuum phase of this unitary. -/
def fixedSite (g t : ℝ) : Product.Op Oscillator :=
  Classical.choose (ray_unitary (fixedLabel g t) (fixedLabel_gram g t))

theorem fixedSite_label (g t : ℝ) (z : Labels) :
    fixedSite g t (ray z) = ray (fixedLabel g t z) :=
  Classical.choose_spec (ray_unitary (fixedLabel g t) (fixedLabel_gram g t)) z

theorem fixedSite_ray (g t : ℝ) (z : Labels) :
    fixedSite g t (ray z) = squeezed (spinor g t z.val).1 (spinor g t z.val).2 :=
  fixedSite_label g t z

theorem fixedSite_zero (g : ℝ) (x : Oscillator) : fixedSite g 0 x = x := by
  have h : fixedSite g 0 = LinearIsometryEquiv.refl ℂ Oscillator := by
    apply ray_ext
    intro z
    rw [fixedSite_label,show fixedLabel g 0 z = z from Subtype.ext (spinor_zero g z.val)]
    rfl
  rw [h]
  rfl

theorem fixedSite_comp (g t u : ℝ) (x : Oscillator) :
    fixedSite g t (fixedSite g u x) = fixedSite g (t+u) x := by
  have h : (fixedSite g u).trans (fixedSite g t) = fixedSite g (t+u) := by
    apply ray_ext
    intro z
    rw [LinearIsometryEquiv.trans_apply,fixedSite_label,fixedSite_label,fixedSite_label]
    exact congrArg ray (Subtype.ext (spinor_comp g t u z.val))
  exact DFunLike.congr_fun h x

theorem fixedSite_symm (g t : ℝ) : (fixedSite g t).symm = fixedSite g (-t) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (fixedSite g t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,fixedSite_comp,add_neg_cancel,fixedSite_zero]

private theorem fixedSite_along {X : Type*} [TopologicalSpace X] (G T : X → ℝ)
    (hg : Continuous G) (hi : Continuous (fun x => (G x)⁻¹)) (ht : Continuous T)
    (v : Oscillator) : Continuous (fun x => fixedSite (G x) (T x) v) := by
  have hr : Continuous (fun x => rho (G x)) :=
    (continuous_const.add (hg.pow 2)).sqrt
  have hτ : Continuous (fun x => tau (G x)) :=
    continuous_const.add ((hg.pow 2).div_const 2)
  have he : Continuous (fun x => (e (G x):ℂ)) :=
    Complex.continuous_ofReal.comp ((hτ.sub hr).div (continuous_const.mul hr)
      (fun x => mul_ne_zero two_ne_zero (rho_pos (G x)).ne'))
  have hd : Continuous (fun x => (d (G x):ℂ)) :=
    Complex.continuous_ofReal.comp ((hg.pow 2).div (continuous_const.mul hr)
      (fun x => mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (rho_pos (G x)).ne'))
  have hs : Continuous (fun x => slow (G x)) := hi.mul ((hτ.sub hr).div_const 2)
  have hp : Continuous (fun x => phase (-(slow (G x))*T x)) :=
    phase_cont.comp (hs.neg.mul ht)
  have hq : Continuous (fun x => phase (-(slow (G x)+gap (G x))*T x)) :=
    phase_cont.comp ((hs.add (hi.mul hr)).neg.mul ht)
  refine ray_strong (A := fun x => fixedSite (G x) (T x)) ?_ v
  intro z
  simp only [fixedSite_label]
  have hc : Continuous (fun x => fixedLabel (G x) (T x) z) := by
    apply Continuous.subtype_mk
    change Continuous (fun x => spinor (G x) (T x) z.val)
    unfold spinor
    fun_prop
  exact ray_continuous.comp hc

theorem fixedSite_time (g : ℝ) (x : Oscillator) :
    Continuous (fun t => fixedSite g t x) :=
  fixedSite_along (fun _ => g) id continuous_const continuous_const continuous_id x

theorem fixedSite_continuous (x : Oscillator) :
    ContinuousOn (fun p : ℝ × ℝ => fixedSite p.1 p.2 x) {p | p.1 ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  exact fixedSite_along (fun p : {p : ℝ × ℝ // p.1 ≠ 0} => p.val.1) (fun p => p.val.2)
    continuous_subtype_val.fst (continuous_subtype_val.fst.inv₀ (fun p => p.property))
    continuous_subtype_val.snd x

#print axioms fixedLabel
#print axioms fixedLabel_val
#print axioms fixedLabel_gram
#print axioms fixedSite
#print axioms fixedSite_label
#print axioms fixedSite_ray
#print axioms fixedSite_zero
#print axioms fixedSite_comp
#print axioms fixedSite_symm
#print axioms fixedSite_time
#print axioms fixedSite_continuous

end ADM.Gowdy.VolumeUV.Frozen
