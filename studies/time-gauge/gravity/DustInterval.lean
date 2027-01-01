import DustEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Lebesgue band characteristic integral

The elementary endpoint formula gives a uniform estimate independent
of the location and width of the band.
-/
noncomputable section
namespace DustEnergy
open MeasureTheory Filter
open scoped Topology

def bandIntegral (a b t : ℝ) :=
  ∫ x in a..b, Complex.exp ((-Complex.I * (t : ℂ)) * (x : ℂ))

theorem bandIntegral_formula (a b t : ℝ) (ht : t ≠ 0) :
    bandIntegral a b t =
      (Complex.exp ((-Complex.I * (t : ℂ)) * (b : ℂ)) -
        Complex.exp ((-Complex.I * (t : ℂ)) * (a : ℂ))) / (-Complex.I * (t : ℂ)) := by
  let c := -Complex.I * (t : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c)
      (Complex.exp (c * (x : ℂ))) x := by
    have h := (hasDerivAt_exp_smul_const c x).div_const c
    simp only [NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ, ← Complex.exp_eq_exp_ℂ,
      ← Complex.coe_smul, smul_eq_mul, mul_div_cancel_right₀ _ hc] at h
    simpa only [mul_comm c] using h
  rw [bandIntegral, sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((show Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ))) by fun_prop).intervalIntegrable a b)

theorem bandIntegral_bound (a b t : ℝ) (ht : t ≠ 0) :
    ‖bandIntegral a b t‖ ≤ 2 / ‖t‖ := by
  have h (x : ℝ) : ‖Complex.exp ((-Complex.I * (t : ℂ)) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [bandIntegral_formula _ _ _ ht, norm_div, norm_mul (-Complex.I), norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [h, h]
  norm_num

theorem bandIntegral_limit (a b : ℝ) :
    Tendsto (bandIntegral a b) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h)
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with t ht
  exact bandIntegral_bound a b t (norm_pos_iff.mp ht)

#print axioms bandIntegral_formula
#print axioms bandIntegral_bound
#print axioms bandIntegral_limit
end DustEnergy
