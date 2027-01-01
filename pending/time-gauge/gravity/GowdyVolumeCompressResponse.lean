import GowdyVolumeCompressFormula

/-! # Fourier profile of the one-sided exponential

The imaginary half-line overlap is computed by a complex antiderivative.
Its magnitude will be a lower bound for leakage across zero frequency. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

def den (q : ℝ) : ℂ := 1/2 + (q : ℂ) * Complex.I

theorem den_ne (q : ℝ) : den q ≠ 0 := by
  intro h
  have hz := congrArg Complex.re h
  norm_num [den] at hz

theorem den_norm (q : ℝ) : ‖den q‖^2 = 1/4 + q^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  norm_num [den]
  ring

def response (q : ℝ) : ℂ :=
  (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) * (den q)⁻¹

theorem response_conj (q : ℝ) : conj (response (-q)) = response q := by
  have h₂ : conj (2:ℂ) = (2:ℂ) := by
    rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]
  simp [response,den,h₂]

private theorem reciprocal_int : Integrable (fun q : ℝ => ‖(den q)⁻¹‖^2) := by
  have hc : Continuous (fun q : ℝ => (den q)⁻¹) :=
    (show Continuous den by unfold den; fun_prop).inv₀ den_ne
  apply (integrable_inv_one_add_sq.const_mul (4:ℝ)).mono'
    (hc.norm.pow 2).aestronglyMeasurable
  refine ae_of_all _ fun q => ?_
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _),norm_inv, inv_pow,den_norm]
  have hp : 0 < 1/4 + q^2 := by positivity
  have hq : 0 < 1 + q^2 := by positivity
  field_simp
  nlinarith [sq_nonneg q]

theorem response_mem : MemLp response 2 volume := by
  have hc : Continuous (fun q : ℝ => (den q)⁻¹) :=
    (show Continuous den by unfold den; fun_prop).inv₀ den_ne
  exact ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    reciprocal_int).const_mul _

private theorem reciprocal_tendsto : Tendsto (fun q : ℝ => (den q)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (f := fun q : ℝ => q) _ tendsto_id
  intro q
  have h := den_norm q
  nlinarith [norm_nonneg (den q)]

private theorem reciprocal_integral :
    (∫ q in Ioi (0 : ℝ), ((den q)⁻¹)^2) = -2 * Complex.I := by
  have hd (q : ℝ) : HasDerivAt (fun r => Complex.I * (den r)⁻¹) (((den q)⁻¹)^2) q := by
    have h : HasDerivAt (fun z : ℂ => 1/2 + z * Complex.I) Complex.I (q : ℂ) := by
      simpa only [one_mul] using
        ((hasDerivAt_id' (q : ℂ)).mul_const Complex.I).const_add (1/2 : ℂ)
    have hd' := ((h.fun_inv (den_ne q)).const_mul Complex.I).comp_ofReal
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg] at hd'
    rw [inv_pow,← one_div]
    exact hd'
  have hi : Integrable (fun q => ((den q)⁻¹)^2) := by
    have hc : Continuous (fun q : ℝ => (den q)⁻¹) :=
      (show Continuous den by unfold den; fun_prop).inv₀ den_ne
    exact (integrable_norm_iff (hc.pow 2).aestronglyMeasurable).mp
      (by simp only [norm_pow]; exact reciprocal_int)
  have ht : Tendsto (fun q : ℝ => Complex.I * (den q)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using reciprocal_tendsto.const_mul Complex.I
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun q _ => hd q) hi.integrableOn ht]
  norm_num [den]
  ring

theorem response_integral :
    (∫ q in Ioi (0 : ℝ), (response q)^2) = -Complex.I / (Real.pi : ℂ) := by
  simp only [response,mul_pow]
  rw [integral_const_mul,reciprocal_integral,← Complex.ofReal_pow,inv_pow,
    Real.sq_sqrt (by positivity)]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

#print axioms den
#print axioms den_ne
#print axioms den_norm
#print axioms response
#print axioms response_conj
#print axioms response_mem
#print axioms response_integral

end ADM.Gowdy.VolumeCompress
