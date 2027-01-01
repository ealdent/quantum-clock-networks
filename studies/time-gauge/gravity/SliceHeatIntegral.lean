import SliceHeatBase
import SliceAverageBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Integrability and time translation of Gaussian orbit vectors -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter MeasureTheory Pair
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {σ : ℝ}

/-- Completing the square gives a Gaussian envelope uniform on complex balls. -/
theorem heat_scalar_le (hσ : 0 < σ) {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (t : ℝ) :
    ‖Complex.exp (-((((t : ℂ) + Complex.I*z) / (σ : ℂ))^2))‖ ≤
      Real.exp (M^2 / σ^2) * Real.exp (-(1 / (2*σ^2)) * t^2) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have he : (-((((t : ℂ) + Complex.I*z) / (σ : ℂ))^2)).re =
      (‖z‖^2 - (t-2*z.im)^2/2) / σ^2 + -(1 / (2*σ^2)) * t^2 := by
    simp only [Complex.neg_re, sq ((t + Complex.I*z)/(σ:ℂ)), Complex.mul_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.I_mul_im]
    rw [show ‖z‖^2 = z.re^2 + z.im^2 by linarith [Complex.sq_norm_sub_sq_re z]]
    field_simp
    ring
  rw [he]
  gcongr
  exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg z) hz _)

omit [CompleteSpace E] in
theorem heat_integrable (hu : GroupLaw U) (x : E) (hσ : 0 < σ) (z : ℂ) :
    Integrable (fun t : ℝ =>
      Complex.exp (-((((t : ℂ) + Complex.I*z) / (σ : ℂ))^2)) • U t x) volume := by
  have hi := (integrable_exp_neg_mul_sq (b:=1 / (2*σ^2)) (by positivity)).const_mul
    (Real.exp (‖z‖^2 / σ^2))
  have hc : Continuous (fun t : ℝ =>
      Complex.exp (-((((t : ℂ) + Complex.I*z) / (σ : ℂ))^2)) • U t x) :=
    Continuous.smul (by fun_prop) (hu.avg_orbit_cont x)
  apply (hi.mul_const ‖x‖).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul,hu.avg_orbit_norm]
  exact mul_le_mul_of_nonneg_right (heat_scalar_le hσ le_rfl t) (norm_nonneg x)

/-- Translation in imaginary time parameter is the original unitary orbit. -/
theorem heat_shift (hu : GroupLaw U) (x : E) (hσ : 0 < σ) (z : ℂ) (t : ℝ) :
    heat U x σ (z + t*Complex.I) = U t (heat U x σ z) := by
  unfold heat
  rw [← (U t).integral_comp_comm (hu.heat_integrable x hσ z),
    ← integral_add_right_eq_self _ t]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  have he : ((r+t:ℝ):ℂ) + Complex.I * (z + t*Complex.I) = r + Complex.I*z := by
    rw [Complex.ofReal_add,mul_add Complex.I,← mul_assoc Complex.I,
      mul_comm Complex.I (t:ℂ),mul_assoc (t:ℂ),Complex.I_mul_I]
    ring
  dsimp only
  rw [he,add_comm r t,hu.add,ContinuousLinearMap.mul_apply,map_smul]

omit [CompleteSpace E] in
/-- A fixed Gaussian weight against the orbit rescaled by σ. -/
theorem heat_zero (_hu : GroupLaw U) (x : E) (hσ : 0 < σ) :
    heat U x σ 0 = (σ : ℂ) • ∫ t : ℝ, (Real.exp (-(t^2)) : ℂ) • U (σ*t) x := by
  rw [heat,Complex.coe_smul,← abs_of_pos hσ,← Measure.integral_comp_inv_mul_left]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [abs_of_pos hσ,mul_zero,add_zero,← Complex.ofReal_div,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,← Complex.ofReal_exp,← mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
  rw [div_eq_inv_mul]

#print axioms heat_scalar_le
#print axioms heat_integrable
#print axioms heat_shift
#print axioms heat_zero
end ADM.Slice.GroupLaw
