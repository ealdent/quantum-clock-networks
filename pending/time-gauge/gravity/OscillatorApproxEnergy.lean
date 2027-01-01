import OscillatorApproxSpectrum

/-! # The residual at short wavelengths measures total excitation -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {F : R → P} {σ : R}

theorem high_generator (m : ℝ) (p : P) :
    Tendsto (fun n => ‖embed (generator m (HJ.mode n) p)‖) atTop
      (𝓝 (|m| * Real.sqrt ((1/2:ℝ) * (form p (number 1 p)).re))) := by
  simp only [generator,LinearMap.smul_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using (number_cost p).sqrt.const_mul |m|

/-- The first derivative of every fixed admissible section vanishes on
these oscillating lapses. The exact remaining cost can be nonzero. -/
theorem residual_limit (h : Section F) (m c : ℝ) (hs : Profile.Positive σ) :
    Tendsto (fun n => ‖residual m c F σ (σ * HJ.mode n)‖) atTop
      (𝓝 (|m| * Real.sqrt ((1/2:ℝ) * (form (F σ) (number 1 (F σ))).re))) := by
  have rate_eq (n : ℕ) : rate (σ * HJ.mode n) σ = HJ.mode n := by
    apply eval_ext
    intro x
    rw [rate_eval _ hs,map_mul,mul_div_cancel_left₀ _ (hs x).ne']
  have a := (h.high_derivative σ σ).norm.const_mul ‖-Complex.I * (c:ℂ)‖
  rw [norm_zero,mul_zero] at a
  have e : Tendsto (fun n => ‖residual m c F σ (σ * HJ.mode n)‖ -
      ‖embed (generator m (HJ.mode n) (F σ))‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) a
    rw [Real.norm_eq_abs]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [residual,rate_eq,add_sub_cancel_right,norm_smul]
  simpa only [sub_add_cancel,zero_add] using e.add (high_generator m (F σ))

theorem residual_energy (h : Section F) (m c : ℝ) (hs : Profile.Positive σ) :
    Tendsto (fun n => ‖residual m c F σ (σ * HJ.mode n)‖ ^ 2) atTop
      (𝓝 (m^2 * ((1/2:ℝ) * (form (F σ) (number 1 (F σ))).re))) := by
  have e := (residual_limit h m c hs).pow 2
  rw [mul_pow,sq_abs,Real.sq_sqrt (mul_nonneg (by norm_num) (number_positive _))] at e
  exact e

/-- The scalar bound applies simultaneously to all relative lapses
bounded pointwise by one, or just to the single sine family. -/
theorem excess_bound (h : Section F) (m c : ℝ) (hs : Profile.Positive σ)
    {ε : ℝ} (he : ∀ n, ‖residual m c F σ (σ * HJ.mode n)‖ ≤ ε) :
    m^2 * ‖excess (embed (F σ))‖ ^ 2 ≤ 2 * ε^2 := by
  have a := le_of_tendsto (residual_energy h m c hs)
    (Eventually.of_forall (fun n => pow_le_pow_left₀ (norm_nonneg _) (he n) 2))
  apply (mul_le_mul_of_nonneg_left (total_gap _) (sq_nonneg m)).trans
  linarith

#print axioms residual_limit
#print axioms residual_energy
#print axioms excess_bound
end ADM.Quantum.HalfFock.Oscillator.Approx
