import OscillatorApproxLower

/-! # A full unit-ball residual obstruction at a single fixed clock -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


def responseSize (f : R) := Real.sqrt ((1/2:ℝ) * avg (f*f))

theorem size_pos {f : R} (h : Profile.Positive f) : 0 < responseSize f := by
  have a : 0 < avg (f*f) := avg_pos _ (fun x => by rw [map_mul]; exact mul_pos (h x) (h x))
  unfold responseSize
  positivity

private theorem mode_rate {σ : R} (hs : Profile.Positive σ) (n : ℕ) :
    rate (σ * HJ.mode n) σ = HJ.mode n := by
  apply eval_ext
  intro x
  rw [rate_eval _ hs,map_mul,mul_div_cancel_left₀ _ (hs x).ne']

private theorem mode_cap (n : ℕ) : ∀ x, |eval x (HJ.mode n)| ≤ 1 := by
  intro x
  rw [HJ.mode_eval]
  exact Real.abs_sin_le_one _

variable {F : R → P} {σ : R}

/-- If the residual is bounded simultaneously on all unit relative lapses,
a one-particle response at the chosen profile forces a nonzero cost in
the value error and residual combined. -/
theorem residual_gap (h : Section F) (m c : ℝ) (σ₀ : R) (hs : Profile.Positive σ)
    {ε : ℝ} (he : ∀ L : R, (∀ x, |eval x L| ≤ 1) → ‖residual m c F σ (σ*L)‖ ≤ ε) :
    |m| * responseSize σ₀ ≤ |m| * ‖embed (F σ) - packet m c σ₀ σ‖ + ε := by
  have b := ((h.high_derivative σ σ).norm.const_mul ‖-Complex.I * (c:ℂ)‖).const_add ε
  have a := (high_field σ₀).const_mul |m|
  have g := b.const_add (|m| * ‖embed (F σ) - packet m c σ₀ σ‖)
  rw [norm_zero,mul_zero,add_zero] at g
  refine le_of_tendsto_of_tendsto' a g fun n => ?_
  apply (packet_action_lower m c σ₀ σ (HJ.mode n) (F σ) (mode_cap n)).trans
  apply add_le_add le_rfl
  let r := σ * HJ.mode n
  have e : embed (generator m (HJ.mode n) (F σ)) =
      residual m c F σ r - (-Complex.I * (c:ℂ)) • derivative F σ r := by
    rw [residual,add_sub_cancel_left,mode_rate hs]
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact add_le_add (he _ (mode_cap n)) le_rfl

/-- Consequently no sequence, nor net, of finite sections can fit even
one value and take the residual to zero uniformly over that unit ball. -/
theorem no_unit_ball {m : ℝ} (hm : m ≠ 0) (c : ℝ) {σ₀ : R}
    (h₀ : Profile.Positive σ₀) (hs : Profile.Positive σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Section F → ‖embed (F σ) - packet m c σ₀ σ‖ < δ →
      ∃ L : R, (∀ x, |eval x L| ≤ 1) ∧ δ < ‖residual m c F σ (σ*L)‖ := by
  let δ := |m| * responseSize σ₀ / (|m| + 1)
  have a := size_pos h₀
  have d : 0 < δ := by unfold δ; positivity
  refine ⟨δ,d,fun F hf b => ?_⟩
  by_contra! e
  have u := residual_gap hf m c σ₀ hs e
  have v : (|m|+1)*δ = |m| * responseSize σ₀ := mul_div_cancel₀ _ (by positivity)
  have w := mul_lt_mul_of_pos_left b (abs_pos.mpr hm)
  linarith

theorem derivative_gap (h : Section F) (m c : ℝ) (σ₀ : R) (hs : Profile.Positive σ)
    {ε : ℝ} (he : ∀ L : R, (∀ x, |eval x L| ≤ 1) →
      ‖derivative F σ (σ*L) - _root_.deriv (fun t : ℝ => packet m c σ₀ (σ+t • (σ*L))) 0‖ ≤ ε) :
    ‖-Complex.I / (c:ℂ)‖ * (|m| * responseSize σ₀) ≤ ε := by
  have a := ((high_field σ₀).const_mul |m|).const_mul ‖-Complex.I / (c:ℂ)‖
  have b := (h.high_derivative σ σ).norm.const_add ε
  rw [norm_zero,add_zero] at b
  refine le_of_tendsto_of_tendsto' a b fun n => ?_
  have e := he (HJ.mode n) (mode_cap n)
  simp only [packet_state,(state_derivative m c σ₀ hs _ _).deriv] at e
  rw [norm_sub_rev] at e
  have w := (norm_le_norm_sub_add _ _).trans (add_le_add e le_rfl)
  rw [norm_smul,mode_rate hs,packet_action_norm] at w
  exact w

#print axioms residual_gap
#print axioms no_unit_ball
#print axioms derivative_gap
end ADM.Quantum.HalfFock.Oscillator.Approx
