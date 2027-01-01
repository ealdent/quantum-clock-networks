import GowdyArealScalingBase
import GowdyProductKernel
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Reciprocal momentum determines the momentum distribution

For square-integrable packets the Fourier coefficients in the reciprocal
momentum coordinate determine the original density. Inversion is a Borel
involution on the whole real line under the convention at zero. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVLaw
open MeasureTheory Filter History ArealEnergy ArealWindow ArealFourier
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 230000

theorem char_inverse (f : Weyl.H) (p : ℝ) :
    charFun ((law f).map (fun k : ℝ => k⁻¹)) p =
      ∫ k : ℝ, Weyl.phase (p / k) * (‖f k‖ : ℂ)^2 := by
  rw [charFun_apply_real, integral_map measurable_inv.aemeasurable
    (by fun_prop), law, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_norm_sq f).aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow,
      Weyl.phase, div_eq_mul_inv, Complex.ofReal_mul, mul_comm]

theorem norm_eq {f g : Weyl.H}
    (h : ∀ p : ℝ, (∫ k : ℝ, Weyl.phase (p / k) * (‖f k‖ : ℂ)^2) =
      ∫ k : ℝ, Weyl.phase (p / k) * (‖g k‖ : ℂ)^2) :
    ∀ᵐ k : ℝ, ‖f k‖ = ‖g k‖ := by
  letI := ArealScaling.law_finite f
  letI := ArealScaling.law_finite g
  have hinv : (law f).map (fun k : ℝ => k⁻¹) = (law g).map (fun k : ℝ => k⁻¹) := by
    apply Measure.ext_of_charFun
    funext p
    rw [char_inverse, char_inverse, h]
  have he := congrArg (fun μ : Measure ℝ => μ.map (fun k : ℝ => k⁻¹)) hinv
  have hi : (Inv.inv : ℝ → ℝ) ∘ Inv.inv = id := funext inv_inv
  change ((law f).map Inv.inv).map Inv.inv = ((law g).map Inv.inv).map Inv.inv at he
  rw [Measure.map_map measurable_inv measurable_inv, Measure.map_map measurable_inv measurable_inv,
    hi, Measure.map_id, Measure.map_id] at he
  have hd := (withDensity_eq_iff_of_sigmaFinite
    (integrable_norm_sq f).aemeasurable.ennreal_ofReal
    (integrable_norm_sq g).aemeasurable.ennreal_ofReal).mp he
  filter_upwards [hd] with k hk
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hk

#print axioms char_inverse
#print axioms norm_eq

end ADM.Gowdy.VolumeUVLaw
