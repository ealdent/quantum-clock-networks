import GowdyVolumeUVShortLow
import GowdyVolumePhaseBase

/-! # First approximation to the rotated pair amplitude

The rotated second component is driven by half the first component.
Replacing that component by one costs only a cubic error, with no
frequency restriction. All integrals are oriented. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def born (w b : ℝ) : ℂ :=
  Complex.exp (-Phase.d w b) * (∫ t in (0:ℝ)..b, Complex.exp (Phase.d w t)/2)

def profile (s : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..1, Complex.exp (I*(s:ℂ)*((u:ℂ)-1))/2

theorem continuous_profile : Continuous profile := by
  unfold profile
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem profile_zero : profile 0 = 1/2 := by
  simp [profile,intervalIntegral.integral_const]

theorem norm_profile (s : ℝ) : ‖profile s‖ ≤ 1/2 := by
  have he : ‖profile s‖ ≤ (1/2:ℝ) * |1-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u _
    rw [show I*(s:ℂ)*((u:ℂ)-1) = ((s*(u-1):ℝ):ℂ)*I by push_cast; ring,
      norm_div,Complex.norm_exp_ofReal_mul_I,norm_two_c]
  simpa using he

variable {w b : ℝ}

theorem Pair.short_u (p : Pair w 0) (hb : |b| ≤ 1) :
    ‖p.u b - 1‖ ≤ Real.exp 2 * |b|^2 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) : ‖p.v t / 2‖ ≤ Real.exp 2 * |b| := by
    have ht' : |t| ≤ |b| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc ht
    have hv := p.short_v (by norm_num) (ht'.trans hb)
    rw [sub_zero] at hv
    rw [norm_div,norm_two_c]
    exact (half_le_self (norm_nonneg _)).trans
      (hv.trans (mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le))
  have h := (convex_uIcc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := p.u) (f' := fun t => p.v t/2) (fun t _ => (p.du t).hasDerivWithinAt)
    hd left_mem_uIcc right_mem_uIcc
  rwa [p.u_init,Real.norm_eq_abs,sub_zero,mul_assoc,← sq] at h

theorem Pair.born_bound (p : Pair w 0) (hb : |b| ≤ 1) :
    ‖p.v b - born w b‖ ≤ Real.exp 2 * |b|^3 := by
  let g := fun t => Complex.exp (Phase.d w t)/2
  let f := fun t => Complex.exp (Phase.d w t) * p.v t - ∫ s in (0:ℝ)..t, g s
  let f' := fun t => Complex.exp (Phase.d w t) * (p.u t - 1)/2
  have hg : Continuous g := by unfold g Phase.d; fun_prop
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hv : HasDerivAt p.v (p.u t/2 - Phase.d w t * p.v t) t := p.dv t
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    refine ((((Phase.d_derivative w t).cexp.mul hv).sub hi)).congr_deriv ?_
    unfold g f'
    ring
  have hm (t : ℝ) (ht : t ∈ uIcc 0 b) : ‖f' t‖ ≤ Real.exp 2 * |b|^2 := by
    have ht' : |t| ≤ |b| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc ht
    unfold f'
    rw [norm_div,norm_mul,Phase.exp_d_norm,one_mul,norm_two_c]
    exact (half_le_self (norm_nonneg _)).trans ((p.short_u (ht'.trans hb)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht' 2) (Real.exp_pos _).le))
  have h := (convex_uIcc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (fun t _ => (hd t).hasDerivWithinAt) hm left_mem_uIcc right_mem_uIcc
  have he : p.v b - born w b = Complex.exp (-Phase.d w b) * (f b - f 0) := by
    simp only [f,g,born,p.v_init,mul_zero,intervalIntegral.integral_same,sub_zero]
    rw [mul_sub,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  rw [he,norm_mul,Complex.exp_neg,norm_inv,Phase.exp_d_norm,inv_one,one_mul]
  rw [Real.norm_eq_abs,sub_zero,mul_assoc,← pow_succ] at h
  exact h

#print axioms born
#print axioms profile
#print axioms continuous_profile
#print axioms profile_zero
#print axioms norm_profile
#print axioms Pair.short_u
#print axioms Pair.born_bound

end ADM.Gowdy.VolumeUV
