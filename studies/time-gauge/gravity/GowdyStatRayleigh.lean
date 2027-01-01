import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Rayleigh tail from the two real Gaussian measures

For independent centered real Gaussian quadratures of variance v > 0,
the probability that their squared radius exceeds a ≥ 0 is exp(-a/(2v)).
The proof uses polar coordinates and an explicit improper integral.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
set_option maxHeartbeats 1150000


private theorem radial_integral {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ r in Ioi a, r * exp (-b*r^2)) = exp (-b*a^2) / (2*b) := by
  let F := fun x : ℝ => -(2*b)⁻¹ * exp (-b*x^2)
  have h (r : ℝ) : HasDerivAt F (r*exp (-b*r^2)) r := by
    convert ((hasDerivAt_pow 2 r).const_mul (-b)).exp.const_mul (-(2*b)⁻¹) using 1
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 (-(2*b)⁻¹ * 0)) :=
    Tendsto.const_mul _ (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr hb)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => h r)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht]
  unfold F
  ring

def exterior (a : ℝ) : Set (ℝ × ℝ) := {z | a < z.1^2+z.2^2}

theorem exterior_measurable (a : ℝ) : MeasurableSet (exterior a) := by
  unfold exterior
  exact measurableSet_lt measurable_const (by fun_prop)

private theorem plane_tail {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (∫ x : ℝ × ℝ, (exterior a).indicator
      (fun z => exp (-b*(z.1^2+z.2^2))) x) = π/b * exp (-b*a) := by
  let g := fun r : ℝ => r * exp (-b*r^2)
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, (Ioi (√a)).indicator g p.1 * 1 := by
      rw [← integral_comp_polarCoord_symm,polarCoord_target]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hs : (p.1 * cos p.2)^2+(p.1 * sin p.2)^2 = p.1^2 := by
        linear_combination p.1^2 * sin_sq_add_cos_sq p.2
      simp only [polarCoord_symm_apply,exterior,Set.indicator,Set.mem_setOf_eq,hs,
        Set.mem_Ioi,Real.sqrt_lt' hr,mul_one,smul_eq_mul,g]
      split <;> simp
    _ = (∫ r in Ioi (0:ℝ), (Ioi (√a)).indicator g r) * ∫ _ : ℝ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul]
      rfl
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,max_eq_right (sqrt_nonneg _),
        setIntegral_const,volume_real_Ioo_of_le (by linarith [pi_pos]),smul_eq_mul]
      unfold g
      rw [radial_integral hb,Real.sq_sqrt ha]
      ring

private theorem gaussian_pair_pdf (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v y =
    (2*π*(v:ℝ))⁻¹ * exp (-(1/(2*(v:ℝ)))*(x^2+y^2)) := by
  simp only [gaussianPDFReal_def,sub_zero]
  rw [mul_mul_mul_comm,← Real.exp_add,← sq,inv_pow,Real.sq_sqrt (by positivity)]
  congr 2
  ring

theorem rayleigh {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).real (exterior a) =
      exp (-a/(2*(v:ℝ))) := by
  have hv' : 0 < (v : ℝ) := hv
  have hp := measurable_gaussianPDF 0 v
  have hf : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 v z.1 * gaussianPDF 0 v z.2) :=
    (hp.comp measurable_fst).mul (hp.comp measurable_snd)
  have htop : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      gaussianPDF 0 v z.1 * gaussianPDF 0 v z.2 < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  rw [← integral_indicator_one (exterior_measurable a),gaussianReal_of_var_ne_zero _ hv.ne',
    prod_withDensity hp hp,integral_withDensity_eq_integral_toReal_smul hf htop]
  calc
    _ = (2*π*(v:ℝ))⁻¹ * ∫ x : ℝ × ℝ, (exterior a).indicator
        (fun z => exp (-(1/(2*(v:ℝ)))*(z.1^2+z.2^2))) x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_mul,gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),gaussian_pair_pdf,smul_eq_mul]
      by_cases hz : z ∈ exterior a <;> simp [hz]
    _ = _ := by
      rw [plane_tail ha (by positivity),
        show -(1/(2*(v:ℝ)))*a = -a/(2*(v:ℝ)) by ring]
      have hp' := Real.pi_pos
      field_simp

#print axioms exterior_measurable
#print axioms rayleigh
end ADM.Gowdy.UV.Stat
