import ModularTime.NegativeSine

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b c : Ω → ℝ}

theorem form {a b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2 ≤ b*c) : 0 ≤ b*(t*t)+(-2*t)*a+c := by
  rcases hb.eq_or_lt with e|e
  · rw [← e,zero_mul] at h
    have p : a = 0 := by nlinarith
    simpa [← e,p] using hc
  apply nonneg_of_mul_nonneg_left _ e
  nlinarith [sq_nonneg (b*t-a)]

theorem price_cs (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ)
    (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (h : ∀ x, (a x)^2 ≤ b x*c x) :
    (∫ x, a x ∂μ)^2 ≤ (∫ x, b x ∂μ)*(∫ x, c x ∂μ) := by
  have d (t : ℝ) : 0 ≤ (∫ x, b x ∂μ)*(t*t)+(-2*(∫ x, a x ∂μ))*t+(∫ x, c x ∂μ) := by
    have p : 0 ≤ ∫ x, b x*(t*t)+(-2*t)*a x+c x ∂μ :=
      integral_nonneg (fun x => form (hb x) (hc x) (h x))
    have j : Integrable (fun x => b x*(t*t)+(-2*t)*a x) μ :=
      (ib.mul_const _).add (ia.const_mul _)
    rw [integral_add j ic,
      integral_add (ib.mul_const _) (ia.const_mul _),integral_mul_const,integral_const_mul] at p
    linarith
  have e := discrim_le_zero d
  unfold discrim at e
  linarith

theorem loss_sq {x : ℝ} (h : 0 ≤ x) :
    (back x ^ 2)^2 ≤ (x-sin x)*(chord x ^ 2/(2*π)) := by
  have q : back x ^ 2 ≤ chord x := by
    unfold back
    rcases le_total (-sin x) 0 with e|e
    · simpa [max_eq_right e] using chord_nonneg x
    rw [max_eq_left e,neg_sq]
    exact sine_sq x
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have w := mul_le_mul (turn_loss h) q (sq_nonneg _) (mul_nonneg
    (sub_nonneg.mpr (sin_le h)) (chord_nonneg x))
  linarith
end
end ModularTime.Zoom
