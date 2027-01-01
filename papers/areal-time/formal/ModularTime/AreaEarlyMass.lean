import ModularTime.AreaEarlyBessel

/-! Absolute integrability of the modified Bessel weight over the
positive axis, including the logarithmic singularity at zero. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1400000

theorem sech_int : IntegrableOn (fun t => 1/cosh t) (Ioi (0:ℝ)) := by
  have hc : Continuous (fun t => 1/cosh t) :=
    continuous_const.div continuous_cosh (fun t => (cosh_pos t).ne')
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (2:ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  have hp := cosh_pos t
  rw [norm_eq_abs,abs_of_pos (by positivity),exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ hp (exp_pos t),cosh_eq]
  linarith only [exp_pos (-t)]

theorem bessel_int : IntegrableOn bessel (Ioi 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := fun p : ℝ × ℝ => beam p.1 p.2
  have hf : Continuous F := by unfold F beam;fun_prop
  have hm : AEStronglyMeasurable F (μ.prod μ) := hf.aestronglyMeasurable
  have he (z t : ℝ) : F (z,t) = exp (-cosh t*z) := by
    unfold F beam
    dsimp only
    rw [neg_mul,neg_mul,mul_comm]
  have hi : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff' hm).mpr
    constructor
    · filter_upwards with t
      simp_rw [he]
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (cosh_pos t)) _
    apply sech_int.congr
    filter_upwards with t
    have hp := cosh_pos t
    simp only [he,norm_eq_abs,abs_of_pos (exp_pos _)]
    unfold μ
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hp),mul_zero,exp_zero,neg_div_neg_eq]
  exact hi.integral_prod_left

theorem scaled_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y => bessel (a*y)*weight y) (Ioi (0:ℝ)) := by
  have hb := (integrableOn_Ioi_comp_mul_left_iff bessel 0 ha).mpr
    (by rw [mul_zero];exact bessel_int)
  have h := hb.bdd_mul weight_cont.aestronglyMeasurable
    ⟨1,fun y => by rw [norm_eq_abs,abs_of_pos (weight_pos y)];exact weight_le y⟩
  simpa only [mul_comm (weight _)] using h

end ModularTime.Gowdy.Early
