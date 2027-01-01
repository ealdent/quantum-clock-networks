import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ModularTime.AreaBandCircle

/-! Push the polynomial law through an arbitrary angular random variable.
The actual Toeplitz lower certificate in AreaLawPrice implies the moment bound. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read Angles Filter
open scoped MatrixOrder ComplexOrder
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : ℕ}
    {v : Fin q → E} {t : Ω → ℝ} {d : ℝ}

theorem mapped_reaches (h : μ.map t=law v) (ht : Measurable t)
    (hv : ∑ j, ‖v j‖^2=1) : Reaches μ t π := by
  intro s hs
  have hh := law_reaches v hv s hs
  rw [← h,Measure.map_apply ht (isOpen_lt continuous_const
    (continuous_id.pow 2)).measurableSet] at hh
  exact hh

theorem mapped_angle (h : μ.map t=law v) (ht : Measurable t) :
    ∀ᵐ w ∂μ, t w ∈ Ioc (-π) π := by
  rw [← ae_map_iff ht.aemeasurable (p := fun x => x ∈ Ioc (-π) π) measurableSet_Ioc,h]
  exact (withDensity_absolutelyContinuous circle (wave v)).ae_le circle_support

theorem angle_integrable [IsFiniteMeasure μ] (h : μ.map t=law v) (ht : Measurable t) :
    Integrable (fun w => t w^2) μ := by
  apply Integrable.of_bound (by fun_prop) (π^2)
  filter_upwards [mapped_angle h ht] with w hw
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hw.1.le,hw.2⟩) 2

theorem wave_integral (v : Fin q → E) (f : ℝ → ℝ) :
    (∫ t, f t ∂law v) = ∫ t, f t*‖series 0 v t‖^2 ∂circle := by
  have hf : ∀ᵐ t ∂circle, wave v t < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [law,integral_withDensity_eq_integral_toReal_smul (wave_meas v) hf f]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem mapped_moment (h : μ.map t=law v) (ht : Measurable t)
    (hv : ∑ j, ‖v j‖^2=1)
    (hg : (energyMatrix q - (↑(d^2) : ℂ) • 1).PosSemidef) :
    d^2 ≤ ∫ w, t w^2 ∂μ := by
  have hm : AEStronglyMeasurable (fun t : ℝ => t^2) (μ.map t) := by fun_prop
  rw [← integral_map ht.aemeasurable hm,h,wave_integral]
  exact history_price v hv hg

end ModularTime.Gowdy.HistoryReader.Spectral
