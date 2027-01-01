import ModularTime.AreaAllocStationary

/-! Apply the explicit input comparison to any bounded displacement.
Variations may adjust the principal representatives because the output is unchanged. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x t : Ω → ℝ} {a d : ℝ}

def BestInput (μ : Measure Ω) (x t : Ω → ℝ) (a d : ℝ) : Prop :=
  ∀ y : Ω → ℝ, Measurable y → Integrable (fun w => (t w-y w)^2) μ →
    a*(∫ w, cos (x w+y w) ∂μ) - √(∫ w, (t w-y w)^2 ∂μ)
      ≤ a*(∫ w, cos (x w) ∂μ)-d

theorem BestInput.stationary (b : BestInput μ x t a d)
    (hx : Measurable x) (ht : Measurable t) (hb : ∀ᵐ w ∂μ, |t w| ≤ π)
    (ha : 0 < a) (hd : 0 < d) (he : (∫ w, t w^2 ∂μ)=d^2) :
    ∀ᵐ w ∂μ, t w=a*d*sin (x w) := by
  let y := fun w => move (a*d) (x w) (t w)
  have hy : Measurable y := by unfold y move; fun_prop
  have hp := mul_pos ha hd
  have hi : Integrable (fun w => (t w-y w)^2) μ := by
    apply Integrable.of_bound (by fun_prop) ((π+1)^2)
    filter_upwards [hb] with w hw
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hr : t w-y w=a*d*(t w+sin (x w))/(1+a*d) := by unfold y move; field_simp; ring
    rw [hr,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < 1+a*d)]
    rw [div_le_iff₀ (by positivity)]
    have hl := (abs_add_le (t w) (sin (x w))).trans (add_le_add hw (abs_sin_le_one _))
    linarith only [mul_le_mul_of_nonneg_left hl hp.le,pi_pos]
  have hi' : Integrable (fun w => t w^2) μ := by
    apply Integrable.of_bound (by fun_prop) (π^2)
    filter_upwards [hb] with w hw
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  obtain ⟨h0,h0'⟩ := toll_mean hx hi' (a*d)
  obtain ⟨h1,h1'⟩ := toll_mean (hx.add hy) hi (a*d)
  have h2 : (fun w => toll (a*d) (x w+y w) (t w-y w)) ≤ᵐ[μ]
      (fun w => toll (a*d) (x w) (t w)) := by
    filter_upwards with w
    exact (le_add_of_nonneg_right (by positivity)).trans (improvement hp.le _ _)
  have h3 := root_to_sq hd (integral_nonneg (fun _ => sq_nonneg _)) (b y hy hi)
  have he' := drop_zero h0 h1 h2 (by rw [h0',h1',he]; exact h3)
  filter_upwards [he'] with w hw
  exact strict_improvement hp.le (le_of_eq hw)

end ModularTime.Gowdy.HistoryReader.Allocation
