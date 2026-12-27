import Frontiers.path_capacity.extensions.StationaryBound

/-! A first phase cancellation at π forces the original Borel law onto the two endpoints with equal weights. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

open PathCode (fair fair_pos)
variable (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem endpoint_law (h : (∫ t : Interval, wave (π * t.val) ∂μ) = 0) :
    μ = balanced := by
  have a : Integrable (fun t : Interval => wave (π * t.val)) μ :=
    sum_exists μ (by unfold wave;fun_prop)
  have b := integral_im a
  change (∫ t : Interval, (wave (π * t.val)).im ∂μ) = (∫ t : Interval, wave (π * t.val) ∂μ).im at b
  have e (x) : (wave x).im = -sin x := (Complex.exp_ofReal_mul_I_im _).trans (sin_neg x)
  simp only [e,h,Complex.zero_im,integral_neg,neg_eq_zero] at b
  have c := integral_re a
  change (∫ t : Interval, (wave (π * t.val)).re ∂μ) = (∫ t : Interval, wave (π * t.val) ∂μ).re at c
  simp only [wave_re,h,Complex.zero_re] at c
  have p : 0 ≤ fun t : Interval => sin (π * t.val) := fun t =>
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.property.1)
      (mul_le_of_le_one_right pi_pos.le t.property.2)
  have q := (integral_eq_zero_iff_of_nonneg p (sum_exists μ (by fun_prop))).mp b
  have ends_only : ∀ᵐ t ∂μ, t = start ∨ t = finish := by
    filter_upwards [q] with t ht
    rcases t.property.1.eq_or_lt with l|l
    · exact .inl (Subtype.ext l.symm)
    rcases t.property.2.eq_or_lt with r|r
    · exact .inr (Subtype.ext r)
    have pos := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos l)
      (mul_lt_of_lt_one_right pi_pos r)
    exact (pos.ne' ht).elim
  have law (f : Interval → ℝ) : (∫ t, f t ∂μ) = ∫ t, f t ∂balanced := by
    let u := (f start + f finish)/2
    let v := (f start - f finish)/2
    have l : f =ᵐ[μ] (fun t => u + v * cos (π*t.val)) := by
      filter_upwards [ends_only] with t ht
      rcases ht with rfl|rfl <;> simp [u,v,start,finish] <;> ring
    rw [integral_congr_ae l,integral_add (integrable_const _)
      (sum_exists μ (by fun_prop)),integral_const_mul,c,
      balanced,integral_tickets ends fair_pos,Fin.sum_univ_two]
    simp [fair,ends,u]
    ring
  apply Measure.ext
  intro s hs
  have m := law (s.indicator 1)
  rw [integral_indicator_one hs,integral_indicator_one hs] at m
  exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp m

theorem endpoint_average (f : Interval → ℂ) :
    (∫ t, f t ∂balanced) = (f start + f finish)/2 := by
  rw [balanced,integral_tickets ends fair_pos,Fin.sum_univ_two]
  simp [ends,fair,Complex.real_smul]
  ring

end
end PathClock.Clock
