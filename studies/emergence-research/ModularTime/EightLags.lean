import ModularTime.EightAngles
import ModularTime.PlanarMixture

noncomputable section
namespace ModularTime.Undated
open Real

open MeasureTheory SpectrumTest

theorem eightLags (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d e f : ℝ) :
    eight (corr μ) a b c d e f ≤ 7*k := by
  have ip (s t : ℝ) : Integrable (fun x => cos (x*s) + cos (x*t)) μ :=
    (integrable_cos μ s).add (integrable_cos μ t)
  have ih (s t u : ℝ) : Integrable (fun x => cos (x*s) + cos (x*t) - cos (x*u)) μ :=
    (ip s t).sub (integrable_cos μ u)
  have ii (s t u v : ℝ) : Integrable (fun x =>
      cos (x*s) + cos (x*t) + (cos (x*u) + cos (x*v))) μ := (ip s t).add (ip u v)
  have j : Integrable (fun x => cos (x*(a-d)) + cos (x*(c-d)) - cos (x*(b-d)) +
      (cos (x*(a-e)) + cos (x*(b-e)) + (cos (x*(c-f)) + cos (x*(b-f))))) μ :=
    (ih _ _ _).add (ii _ _ _ _)
  unfold eight corr
  rw [← integral_add (integrable_cos _ _) (integrable_cos _ _),
    ← integral_sub (ip _ _) (integrable_cos _ _),
    ← integral_add (integrable_cos _ _) (integrable_cos _ _),
    ← integral_add (integrable_cos _ _) (integrable_cos _ _), ← integral_add (ip _ _) (ip _ _),
    ← integral_add (ih _ _ _) (ii _ _ _ _), ← integral_const_mul,
    ← integral_sub j ((integrable_cos μ _).const_mul k)]
  refine le_trans (integral_mono (j.sub ((integrable_cos μ _).const_mul k))
      (integrable_const (7*k)) ?_) (by simp)
  intro x
  simpa only [Pi.sub_apply, mul_sub, eight] using eightAngles (x*a) (x*b) (x*c) (x*d) (x*e) (x*f)

end ModularTime.Undated

