import ModularTime.AreaEarlyLogMass
import ModularTime.AreaEarlyLogDiff

/-! Exact cancellation between the transported position power
and the position variance of the instantaneous ground. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov Shared
set_option maxHeartbeats 1200000

def mismatch (x : ℝ) := (power (log x)-atten (1/(2*x)))/x

theorem atten_int (u : ℝ) :
    IntegrableOn (fun v => atten (ratio u v)*bessel v) (Ioi (0:ℝ)) :=
  mult_int atten_cont (fun z => ⟨(weight_pos z).le.trans (atten_bounds z).1,
      (atten_bounds z).2⟩) u

theorem contrast_average {x : ℝ} (hx : 0 < x) :
    (2/π)*(∫ v in Ioi (0:ℝ), contrast v x*bessel v) = mismatch x := by
  have he (v : ℝ) : contrast v x*bessel v =
      (atten (ratio (log x) v)*bessel v-atten (1/(2*x))*bessel v)/x := by
    rw [contrast,ratio,exp_log hx,div_mul_eq_mul_div,sub_mul]
  simp_rw [he,integral_div]
  rw [integral_sub (atten_int _) (bessel_int.const_mul _),
    integral_const_mul,bessel_mass.2,mismatch,power]
  field_simp

theorem bessel_measurable : Measurable bessel :=
  (show Continuous (Function.uncurry beam) by
    unfold Function.uncurry beam;fun_prop).stronglyMeasurable.integral_prod_right
      (ν:=volume.restrict (Ioi (0:ℝ))) |>.measurable

theorem mismatch_moment :
    IntegrableOn mismatch (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), mismatch x) = eulerMascheroniConstant+log 2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := fun x v => contrast v x*bessel v
  have hm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f contrast
    have ha := atten_cont.measurable
    have hb := bessel_measurable
    fun_prop
  have hp : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      exact (contrast_mass hv).1.mul_const (bessel v)
    apply log_bessel_mass.1.abs.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
    change |log v*bessel v| = ∫ x in Ioi (0:ℝ), ‖contrast v x*bessel v‖
    simp_rw [norm_eq_abs,abs_mul,integral_mul_const,(contrast_mass hv).2.2]
  have hg : (fun x => (2/π)*∫ v, f x v ∂μ) =ᵐ[μ] mismatch :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun _ hx => contrast_average hx)
  refine ⟨(hp.integral_prod_left.const_mul (2/π)).congr hg,?_⟩
  have he : (fun v => ∫ x, f x v ∂μ) =ᵐ[μ] (fun v => -(log v*bessel v)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
    unfold f μ
    rw [integral_mul_const,(contrast_mass hv).2.1,neg_mul]
  rw [← integral_congr_ae hg,integral_const_mul,integral_integral_swap hp,
    integral_congr_ae he,integral_neg]
  unfold μ
  rw [log_bessel_mass.2]
  field_simp

end ModularTime.Gowdy.Early
