import ModularTime.DriftExperiment
import ModularTime.DriftProduct

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Copy
variable {W : Copy V H} {U : ℝ → H →L[ℝ] H} {T : ℝ → V →L[ℝ] V}
variable {h a e : ℝ}

namespace Delay
variable (D : W.Delay U T h a e)
include D

theorem form (t : ℝ) :
    ‖W.C (U t)-T t‖ ≤ (32*a^2+2*e)*(span h t)^2 := by
  have r := D.step.all D.symmetric t
  convert r using 1
  unfold span
  ring

theorem pair (t : ℝ) :
    W.Fit (U t) (T t) (span h t * a) ((32*a^2+2*e)*(span h t)^2) where
  small := D.small t
  large := D.large t
  leave := D.leave t
  enter := D.enter t
  watch := D.form t

/-- Uniform in the dimension and generator of the larger system. -/
theorem question {Q : H →L[ℝ] H} {P : V →L[ℝ] V}
    {b f : ℝ} (p : W.Fit Q P b f) (t : ℝ) :
    ‖W.C (U t*Q*U (-t))-T t*P*T (-t)‖ ≤
       2*(32*a^2+2*e)*(span h t)^2 + f + 4*a*span h t*b + 2*a^2*(span h t)^2 := by
  have r := (((D.pair t).product p).product (D.pair (-t))).watch
  rw [show span h (-t)=span h t by rw [span,span,abs_neg]] at r
  convert r using 1
  ring

end Delay
end Copy
end ModularTime.Drift

