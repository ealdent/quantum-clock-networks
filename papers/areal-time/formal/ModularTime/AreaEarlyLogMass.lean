import ModularTime.AreaEarlySech

/-! Logarithmic moment of the integral representation of K₀.
Absolute integrability justifies reversing the ray integrals. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 410000

theorem log_ray_bound {c : ℝ} (hc : 1 ≤ c) :
    (∫ z in Ioi (0:ℝ), ‖log z*exp (-(c*z))‖) ≤
    (∫ z in Ioi (0:ℝ), |log z*exp (-z)|)*(1/c)+log c/c := by
  have hp := zero_lt_one.trans_le hc
  let g := fun t => |log t*exp (-t)|+log c*exp (-t)
  have hi : IntegrableOn g (Ioi 0) :=
    log_exp_int.abs.add ((integrableOn_exp_neg_Ioi 0).const_mul (log c))
  have hj := (integrableOn_Ioi_comp_mul_left_iff g 0 hp).mpr (by rw [mul_zero];exact hi)
  refine (integral_mono_ae (log_rescale hp).1.norm hj ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    unfold g
    rw [norm_eq_abs,log_mul hp.ne' (ne_of_gt hz),add_mul]
    have ht (x y : ℝ) (hy : 0 ≤ y) : |x| ≤ |y+x|+y := by
      have h := abs_sub (y+x) y
      rw [add_sub_cancel_left,abs_of_nonneg hy] at h
      exact h
    exact ht _ _ (mul_nonneg (log_nonneg hc) (exp_pos _).le)
  rw [integral_comp_mul_left_Ioi g 0 hp,mul_zero,smul_eq_mul]
  unfold g
  rw [integral_add log_exp_int.abs ((integrableOn_exp_neg_Ioi 0).const_mul (log c)),
    integral_const_mul,integral_exp_neg_Ioi,neg_zero,exp_zero]
  exact le_of_eq (by ring)

theorem log_bessel_mass :
    IntegrableOn (fun v => log v*bessel v) (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), log v*bessel v) = -(eulerMascheroniConstant+log 2)*π/2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := fun z t => log z*exp (-(cosh t*z))
  have hm : Measurable (Function.uncurry f) := by unfold Function.uncurry f;fun_prop
  have hp : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun t => (log_rescale (cosh_pos t)).1),?_⟩
    apply ((sech_int.const_mul (∫ z in Ioi (0:ℝ), |log z*exp (-z)|)).add
      sech_log_int).mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards with t
    rw [norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    dsimp only [Function.uncurry, Pi.add_apply,f,μ]
    apply log_ray_bound (c:=cosh t)
    exact one_le_cosh t
  have hg (z : ℝ) : (∫ t, f z t ∂μ) = log z*bessel z := by
    unfold f μ bessel beam
    rw [integral_const_mul]
    simp_rw [neg_mul,mul_comm z]
  refine ⟨hp.integral_prod_left.congr (Eventually.of_forall hg),?_⟩
  have he (t : ℝ) : (∫ z, f z t ∂μ) =
      -eulerMascheroniConstant*(1/cosh t)-log (cosh t)/cosh t := by
    rw [← mul_div_assoc,mul_one,← sub_div]
    exact (log_rescale (cosh_pos t)).2
  have hs := integral_integral_swap hp
  change (∫ z, (∫ t, f z t ∂μ) ∂μ) = (∫ t, (∫ z, f z t ∂μ) ∂μ) at hs
  simp_rw [hg,he] at hs
  unfold μ at hs
  rw [hs,integral_sub (sech_int.const_mul _) sech_log_int,integral_const_mul,
    sech_mass,sech_log_moment]
  ring

end ModularTime.Gowdy.Early
