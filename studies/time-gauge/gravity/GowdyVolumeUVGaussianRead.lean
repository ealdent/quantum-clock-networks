import GowdyVolumeUVGaussianReadBase

/-! # Gaussian acceptance from the physical translation coefficients -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest

open History (Kin shift)
open ArealFourier (fourier)
open ArealWindow (law)
open MeasureTheory
open Weyl (phase phase_norm prefactor)
open scoped InnerProductSpace ComplexConjugate

private def kernel (t q : ℝ) : ℂ := (weight t:ℂ) * phase ((-t)*q)

private theorem kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry kernel) (volume.prod μ) := by
  have hc : Continuous (Function.uncurry kernel) := by
    unfold Function.uncurry kernel weight phase
    fun_prop
  apply (integrable_weight.comp_fst μ).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simp only [Function.uncurry,kernel,norm_mul,phase_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (weight_pos _).le,le_refl]

private theorem kernel_avg (μ : Measure ℝ) (t : ℝ) :
    (∫ q : ℝ, kernel t q ∂μ) = (weight t:ℂ) * charFun μ (-t) := by
  simp only [kernel,phase,integral_const_mul,charFun_apply_real,Complex.ofReal_mul]

theorem integrable_weight_char (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ => (weight t:ℂ) * charFun μ (-t)) := by
  have h := (kernel_integrable μ).integral_prod_left
  change Integrable (fun t : ℝ => ∫ q : ℝ, kernel t q ∂μ) at h
  simpa only [kernel_avg] using h

/-- This averaging identity also holds for unnormalized finite measures. -/
theorem weight_char (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ t : ℝ, (weight t:ℂ) * charFun μ (-t)) =
      ((∫ q : ℝ, Real.exp (-q^2) ∂μ : ℝ) : ℂ) := by
  calc
    _ = ∫ t : ℝ, ∫ q : ℝ, kernel t q ∂μ := by simp_rw [kernel_avg]
    _ = ∫ q : ℝ, (∫ t : ℝ, kernel t q) ∂μ := integral_integral_swap (kernel_integrable μ)
    _ = _ := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      refine ae_of_all _ fun q => ?_
      simpa only [kernel,neg_mul,mul_comm q,neg_sq] using weight_fourier (-q)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integrable_accept (x : Kin E) :
    Integrable (fun t : ℝ => weight t * (⟪x,shift t x⟫_ℂ).re) := by
  letI := ArealScaling.law_finite (fourier x)
  have h := (integrable_weight_char (law (fourier x))).re
  simpa only [char_space,neg_neg,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using h

theorem accept_eq (x : Kin E) :
    accept x = ∫ t : ℝ, weight t * (⟪x,shift t x⟫_ℂ).re := by
  let μ := law (fourier x)
  letI : IsFiniteMeasure μ := ArealScaling.law_finite _
  have h := integral_re (integrable_weight_char μ)
  rw [weight_char] at h
  simpa only [μ,accept,char_space,neg_neg,RCLike.re_to_complex,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h.symm

#print axioms integrable_weight_char
#print axioms weight_char
#print axioms integrable_accept
#print axioms accept_eq

end ADM.Gowdy.VolumeUV.GeometryTest
