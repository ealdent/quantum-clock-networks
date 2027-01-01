import GowdyVolumeTraceAE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiating half-line probabilities and coefficients

All derivatives are with respect to the scalar threshold. The coefficients
allow different input vectors, different bandwidths and any bounded fibre
operator. The derivative is taken on the continuous representative. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

theorem integral_derivative {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] {g : ℝ → D} (hg : Continuous g) (hi : Integrable g) (c : ℝ) :
    HasDerivAt (fun t => ∫ q in Iic t, g q) (g c) c := by
  have h : HasDerivAt (fun t => ∫ q in (0:ℝ)..t, g q) (g c) c :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he (t : ℝ) : (∫ q in Iic t, g q) =
      (∫ q in (0:ℝ)..t, g q) + ∫ q in Iic (0:ℝ), g q :=
    sub_eq_iff_eq_add.mp <| intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  convert h.add_const (∫ q in Iic (0:ℝ), g q) using 1
  funext t
  exact he t

theorem T_integrable_sq (hx : Band R x) :
    Integrable (fun q => ‖T R q x‖^2) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp (fourier x)).1).mp
    (Lp.memLp (fourier x))
  apply h.congr
  filter_upwards [T_ae hx] with q hq
  rw [hq]

theorem probability {S : Set ℝ} (hS : MeasurableSet S) (hx : Band R x) :
    ‖event hS (fourier x)‖^2 = ∫ q in S, ‖T R q x‖^2 := by
  rw [event_norm_sq]
  apply integral_congr_ae
  filter_upwards [(T_ae hx).filter_mono ae_restrict_le] with q hq
  rw [hq]

theorem derivative (hx : Band R x) (c : ℝ) :
    HasDerivAt (fun t => ‖event (measurableSet_Iic (a := t)) (fourier x)‖^2)
      (‖T R c x‖^2) c := by
  simp_rw [probability measurableSet_Iic hx]
  exact integral_derivative ((T_continuous R x).norm.pow 2) (T_integrable_sq hx) c

omit [CompleteSpace E] in
theorem compLp_event {S : Set ℝ} (hS : MeasurableSet S)
    (C : E →L[ℂ] E) (y : Kin E) :
    C.compLp (event hS y) = event hS (C.compLp y) := by
  apply Lp.ext
  filter_upwards [C.coeFn_compLp (event hS y),event_ae hS (C.compLp y),
    C.coeFn_compLp y,event_ae hS y] with q h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄]
  by_cases h : q ∈ S
  · rw [indicator_of_mem h,indicator_of_mem h,h₃]
  rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

variable {R' : ℝ} {y : Kin E}

theorem T_integrable_pair (hx : Band R x) (hy : Band R' y) (C : E →L[ℂ] E) :
    Integrable (fun q => ⟪T R q x,C (T R' q y)⟫_ℂ) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (fourier x) (C.compLp (fourier y))).congr
  filter_upwards [T_ae hx,T_ae hy,C.coeFn_compLp (fourier y)] with q h₁ h₂ h₃
  rw [h₁,h₃,h₂]

theorem coefficient {S : Set ℝ} (hS : MeasurableSet S)
    (hx : Band R x) (hy : Band R' y) (C : E →L[ℂ] E) :
    ⟪event hS (fourier x),C.compLp (event hS (fourier y))⟫_ℂ =
      ∫ q in S, ⟪T R q x,C (T R' q y)⟫_ℂ := by
  rw [compLp_event,event_inner,event_idem,event_coefficient]
  apply integral_congr_ae
  filter_upwards [(T_ae hx).filter_mono ae_restrict_le,(T_ae hy).filter_mono ae_restrict_le,
    (C.coeFn_compLp' (fourier y)).filter_mono ae_restrict_le] with q h₁ h₂ h₃
  rw [h₁,h₃,h₂]

theorem derivative_pair (hx : Band R x) (hy : Band R' y) (C : E →L[ℂ] E) (c : ℝ) :
    HasDerivAt (fun t => ⟪event (measurableSet_Iic (a := t)) (fourier x),
      C.compLp (event (measurableSet_Iic (a := t)) (fourier y))⟫_ℂ)
      ⟪T R c x,C (T R' c y)⟫_ℂ c := by
  simp_rw [coefficient measurableSet_Iic hx hy C]
  have h : Continuous (fun q => ⟪T R q x,C (T R' q y)⟫_ℂ) :=
    (T_continuous R x).inner (C.continuous.comp (T_continuous R' y))
  exact integral_derivative h (T_integrable_pair hx hy C) c

theorem derivative_inner (hx : Band R x) (C : E →L[ℂ] E) (c : ℝ) :
    HasDerivAt (fun t => (⟪event (measurableSet_Iic (a := t)) (fourier x),
      C.compLp (event (measurableSet_Iic (a := t)) (fourier x))⟫_ℂ).re)
      (⟪T R c x,C (T R c x)⟫_ℂ).re c := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt c (derivative_pair hx hx C c)
  simp only [Function.comp_def,Complex.reCLM_apply] at h
  exact h

#print axioms integral_derivative
#print axioms T_integrable_sq
#print axioms probability
#print axioms derivative
#print axioms compLp_event
#print axioms T_integrable_pair
#print axioms coefficient
#print axioms derivative_pair
#print axioms derivative_inner

end ADM.Gowdy.VolumeTrace
