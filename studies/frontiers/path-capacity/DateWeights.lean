import Frontiers.path_capacity.extensions.EndpointDates

/-! Identity of the original Borel laws at saturation, with no discretization or reinstatement of unobserved dates. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def early := μ.real {start}

theorem sum_ends (h : extreme μ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Interval → E) :
    (∫ t, f t ∂μ) = early μ • f start + μ.real {finish} • f finish := by
  have ne : start ≠ finish := by simp [start,finish]
  have a : f =ᵐ[μ] fun t =>
      ({start} : Set Interval).indicator (fun _ => f start) t +
      ({finish} : Set Interval).indicator (fun _ => f finish) t := by
    unfold extreme at h
    filter_upwards [h] with t ht
    rcases ht with rfl|rfl <;> simp [ne,Ne.symm ne]
  rw [integral_congr_ae a,integral_add
    ((integrable_const _).indicator (measurableSet_singleton _))
    ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ (measurableSet_singleton _),
    integral_indicator_const _ (measurableSet_singleton _)]
  rfl

theorem late (h : extreme μ) : μ.real {finish} = 1 - early μ := by
  have u := sum_ends μ h (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one] at u
  simp at u
  linarith

theorem concentrated (x : Interval) (h : ∀ f : Interval → ℝ, (∫ t, f t ∂μ) = f x) :
    μ = Measure.dirac x := by
  apply Measure.ext
  intro s hs
  have e : (∫ t, s.indicator (1:Interval → ℝ) t ∂μ) =
      (∫ t, s.indicator (1:Interval → ℝ) t ∂Measure.dirac x) := by rw [h,integral_dirac]
  rw [integral_indicator_one hs,integral_indicator_one hs] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

theorem at_start (h : extreme μ) (e : early μ = 1) : μ = Measure.dirac start := by
  apply concentrated
  intro f
  rw [sum_ends μ h,late μ h,e]
  simp

theorem at_end (h : extreme μ) (e : early μ = 0) : μ = Measure.dirac finish := by
  apply concentrated
  intro f
  rw [sum_ends μ h,late μ h,e]
  simp

theorem opposite (e : phase μ π + phase ν π = 0) : early μ + early ν = 1 := by
  obtain ⟨h,k⟩ := either_end μ ν e
  have m : wave π = -1 := Clock.antipodal (.inl rfl)
  rw [phase,phase,sum_ends μ h,sum_ends ν k,late μ h,late ν k] at e
  simp only [start,finish,mul_zero,mul_one,show wave 0 = 1 by simp [wave],m] at e
  have u := congrArg Complex.re e
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.one_re,Complex.neg_re,
    Complex.zero_re] at u
  linarith

end
end DateBit
