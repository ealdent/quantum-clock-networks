import ModularTime.AreaAllocInput

/-! Strict variance in an active tag. Equality in the slope comparison
would concentrate the output on a single cosine level. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x t : Ω → ℝ} {a d u : ℝ}

theorem square_cos_int (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x)
    (u : ℝ) : Integrable (fun w => (cos (x w)-u)^2) μ := by
  apply Integrable.of_bound (by fun_prop) ((1+|u|)^2)
  filter_upwards with w
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (abs_cos_le_one _) le_rfl)) 2

theorem gap_id (hx : Measurable x) (hi : Integrable (fun w => t w^2) μ)
    (he : (∫ w, t w^2 ∂μ)=d^2) (hu : (∫ w, cos (x w) ∂μ)=u)
    (h : ∀ᵐ w ∂μ, t w=a*d*sin (x w)) :
    d^2+(a*d)^2*(∫ w, (cos (x w)-u)^2 ∂μ)=(a*d)^2*(1-u^2) := by
  have h1 := (square_cos_int μ hx u).const_mul ((a*d)^2)
  have h2 := (cos_int μ hx).const_mul (2*(a*d)^2*u)
  have hid : (∫ w, t w^2+(a*d)^2*(cos (x w)-u)^2+2*(a*d)^2*u*cos (x w) ∂μ) =
      ∫ _ : Ω, (a*d)^2*(1+u^2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with w hw
    rw [hw]
    linear_combination (a*d)^2*sin_sq_add_cos_sq (x w)
  have hi1 : Integrable (fun w => t w^2+(a*d)^2*(cos (x w)-u)^2) μ := hi.add h1
  rw [integral_add hi1 h2,integral_add hi h1,integral_const_mul,
    integral_const_mul,he,hu,integral_const] at hid
  simp [measureReal_def] at hid
  linarith only [hid]

theorem gap_strict (hx : Measurable x) (hi : Integrable (fun w => t w^2) μ)
    (he : (∫ w, t w^2 ∂μ)=d^2) (hu : (∫ w, cos (x w) ∂μ)=u)
    (ha : 0 < a) (hd : 0 < d) (h : ∀ᵐ w ∂μ, t w=a*d*sin (x w))
    (ho : ∀ v : ℝ, ¬∀ᵐ w ∂μ, cos (x w+t w)=v) :
    1 < a^2*(1-u^2) := by
  have hp : 0 < ∫ w, (cos (x w)-u)^2 ∂μ := by
    apply (integral_nonneg fun _ => sq_nonneg _).lt_of_ne
    intro hz
    have hh := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun _ => sq_nonneg _)) (square_cos_int μ hx u)).mp hz.symm
    have hc : ∀ᵐ w ∂μ, cos (x w) = u := hh.mono fun w hw =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
    obtain ⟨z,hz'⟩ := hc.exists
    apply ho (cos (x z+a*d*sin (x z)))
    filter_upwards [hc,h] with w hw ht
    rw [ht]
    exact same_cos hw hz'
  apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
  linarith only [gap_id hx hi he hu h,mul_pos (sq_pos_of_pos (mul_pos ha hd)) hp]

end ModularTime.Gowdy.HistoryReader.Allocation
