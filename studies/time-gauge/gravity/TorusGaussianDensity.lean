import TorusAntiWickGlobalOperator
import TorusGaussianDensityFourier
import TorusGaussianDensityMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Density of mixed monomials for the finite complex Gaussian law -/
noncomputable section
namespace ADM.Quantum.Osgood
open MeasureTheory
open scoped ComplexConjugate Real
open AntiWick.Infinite (law law_finite joint joint_pos joint_integrable density)

variable {κ : Type} [Fintype κ]

namespace GaussianDensity

private theorem joint_eq (z : κ → ℂ) :
    joint z = Real.exp (-(∑ i, ‖z i‖ ^ 2)) / π ^ Fintype.card κ := by
  simp only [joint, density, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    Finset.prod_const, Finset.card_univ]

private theorem norm_sq_le (z : κ → ℂ) : ‖z‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg z) hs).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Absorb the exponential of the linear functional into a wider Gaussian. -/
private theorem joint_bound (p : StrongDual ℝ (κ → ℂ)) (z : κ → ℂ) :
    joint z * Real.exp ‖p z‖ ^ 2 ≤ Real.exp (2 * ‖p‖ ^ 2) * joint ((1 / 2 : ℝ) • z) := by
  rw [joint_eq, joint_eq, div_mul_eq_mul_div, ← mul_div_assoc, sq,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith [norm_sq_le z, p.le_opNorm z, sq_nonneg (‖p‖ - ‖z‖ / 2), sq_nonneg ‖z‖]

theorem exp_mem (p : StrongDual ℝ (κ → ℂ)) :
    MemLp (fun z => Real.exp ‖p z‖) 2 (law κ) := by
  have hm : Measurable (fun z : κ → ℂ => ENNReal.ofReal (joint z)) := by
    apply Measurable.ennreal_ofReal
    unfold joint density
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), law_finite,
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (joint_pos _).le, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hi := (joint_integrable (ι := κ)).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)
  apply (hi.const_mul (Real.exp (2 * ‖p‖ ^ 2))).mono'
  · unfold joint density
    fun_prop
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (joint_pos z).le (sq_nonneg _))]
  exact joint_bound p z

variable [DecidableEq κ]

private theorem phase_zero (w : Lp ℂ 2 (law κ))
    (hw : ∀ μ ν : Multiset κ,
      (∫ z, Bargmann.mono μ z * conj (Bargmann.mono ν z) * w z ∂law κ) = 0)
    (p : StrongDual ℝ (κ → ℂ)) :
    (∫ z, Complex.exp (p z * Complex.I) * w z ∂law κ) = 0 := by
  let F (n : ℕ) (z : κ → ℂ) := ((p z : ℂ) * Complex.I) ^ n / n.factorial * w z
  let G (n : ℕ) (z : κ → ℂ) := ‖p z‖ ^ n / n.factorial * ‖w z‖
  have hG (z : κ → ℂ) : HasSum (fun n => G n z) (Real.exp ‖p z‖ * ‖w z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ ‖p z‖).mul_right _
  have hF (n : ℕ) : (∫ z, F n z ∂law κ) = 0 := by
    have he (z : κ → ℂ) :
        F n z = (Complex.I ^ n / n.factorial) * ((p z : ℂ) ^ n * w z) := by
      unfold F
      rw [mul_pow]
      ring
    simp_rw [he]
    rw [integral_const_mul, dual_moments w hw p n, mul_zero]
  have hs : HasSum (fun n => ∫ z, F n z ∂law κ)
      (∫ z, Complex.exp (p z * Complex.I) * w z ∂law κ) := by
    apply hasSum_integral_of_dominated_convergence G
    · intro n
      exact AEStronglyMeasurable.mul (by fun_prop) (Lp.aestronglyMeasurable w)
    · intro n
      filter_upwards with z
      simp only [F, G, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I,
        mul_one, Complex.norm_natCast, le_refl]
    · exact ae_of_all _ fun z => (hG z).summable
    · simp_rw [fun z => (hG z).tsum_eq]
      exact (exp_mem p).integrable_mul (Lp.memLp w).norm
    · filter_upwards with z
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp ℂ ((p z : ℂ) * Complex.I)).mul_right _
  simpa only [hF, tsum_zero] using hs.tsum_eq.symm

end GaussianDensity

/-- An L² function orthogonal to all mixed occupation monomials vanishes. -/
theorem density_modes [DecidableEq κ] (w : Lp ℂ 2 (AntiWick.Infinite.law κ))
    (hw : ∀ μ ν : Multiset κ,
      (∫ z, Bargmann.mono μ z * conj (Bargmann.mono ν z) * w z ∂AntiWick.Infinite.law κ) = 0) :
    w = 0 := by
  have hf := (Lp.memLp w).integrable (by norm_num)
  have hz := GaussianDensity.fourier_zero hf (GaussianDensity.phase_zero w hw)
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 (law κ)] with z h h0
  exact h.trans h0.symm

#print axioms density_modes

end ADM.Quantum.Osgood
