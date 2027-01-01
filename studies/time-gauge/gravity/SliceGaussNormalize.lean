import SliceGaussTail

/-! # A unit window and its inverse Fourier transform -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

namespace Gaussian

variable {R : ℝ}

def window (R : ℝ) : H := (‖cut R‖:ℂ)⁻¹ • cut R

theorem cut_ne (hR : 0 < R) : ‖cut R‖ ≠ 0 := by
  intro he
  have h := tail hR.le
  rw [norm_eq_zero.mp he,zero_sub,norm_neg,vacuum_norm,one_pow] at h
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hR))).not_ge h

theorem unit (hR : 0 < R) : ‖window R‖ = 1 := by
  rw [window,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (cut_ne hR)]

theorem supported (R : ℝ) : Shift.Supported (Icc (-R) R) (window R) := by
  filter_upwards [Lp.coeFn_smul (‖cut R‖:ℂ)⁻¹ (cut R),cut_ae R] with r hr hc h
  rw [window,hr,Pi.smul_apply,hc,indicator_of_notMem h,smul_zero]

theorem even (R : ℝ) :
    ∀ᵐ r ∂volume, ‖window R (-r)‖^2 = ‖window R r‖^2 := by
  have hw : ⇑(window R) =ᵐ[volume] fun r =>
      (‖cut R‖:ℂ)⁻¹ • (Icc (-R) R).indicator (shape 1 0) r := by
    have hv : ⇑vacuum =ᵐ[volume] shape 1 0 := gaussian_ae 1 0 zero_lt_one
    filter_upwards [Lp.coeFn_smul (‖cut R‖:ℂ)⁻¹ (cut R),cut_ae R,hv] with r hr hc hx
    rw [window,hr,Pi.smul_apply,hc]
    by_cases h : r ∈ Icc (-R) R
    · rw [indicator_of_mem h,indicator_of_mem h,hx]
    rw [indicator_of_notMem h,indicator_of_notMem h]
  filter_upwards [hw,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hw]
    with r hp hn
  have he : -r ∈ Icc (-R) R ↔ r ∈ Icc (-R) R := by
    simp only [mem_Icc,neg_le_neg_iff,neg_le, and_comm]
  rw [hn,hp]
  by_cases h : r ∈ Icc (-R) R
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h,norm_smul,norm_smul,
      mul_pow,mul_pow,shape_norm_sq,shape_norm_sq,neg_sq]
  rw [indicator_of_notMem (mt he.mp h),indicator_of_notMem h]

/-- Reweight the Fourier-invariant comparison vector instead of adding a
separate normalization error. The remaining squared error is exactly the
discarded Gaussian probability. -/
theorem window_error (hR : 0 < R) :
    ‖fourier.symm (window R) - window R‖ ≤ 2 * Real.exp (-(R^2)/2) := by
  let w := (‖cut R‖:ℂ) • vacuum
  have hi : ⟪window R,w⟫_ℂ = ⟪cut R,vacuum⟫_ℂ := by
    have hc := Complex.ofReal_ne_zero.mpr (cut_ne hR)
    rw [window,show w = (‖cut R‖:ℂ) • vacuum from rfl,inner_smul_right,inner_smul_left,map_inv₀,
      Complex.conj_ofReal,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  have he : ‖window R - w‖^2 = ‖cut R - vacuum‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hi,unit hR,vacuum_norm,
      show ‖w‖ = ‖cut R‖ by
        rw [show w = (‖cut R‖:ℂ) • vacuum from rfl,norm_smul,vacuum_norm,mul_one,
          Complex.norm_real,Real.norm_eq_abs,abs_norm]]
    ring
  have hb : ‖window R - w‖ ≤ Real.exp (-(R^2)/2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [he,sq (Real.exp _),← Real.exp_add,add_halves]
    exact tail hR.le
  have hf : fourier w = w := by unfold w; rw [map_smul,fourier_vacuum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
  rw [← fourier.norm_map (fourier.symm (window R) - w),map_sub,
    LinearIsometryEquiv.apply_symm_apply,hf,norm_sub_rev w,two_mul]
  exact add_le_add hb hb

end Gaussian

#print axioms Gaussian.unit
#print axioms Gaussian.supported
#print axioms Gaussian.even
#print axioms Gaussian.window_error
end ADM.Slice.Hardy
