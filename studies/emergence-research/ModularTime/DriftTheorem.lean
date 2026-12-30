import ModularTime.DriftLuders
import ModularTime.DriftClock

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap
open scoped InnerProductSpace
open ModularTime.HiddenLine
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Copy
variable {W : Copy V H} (orth : W.read = adjoint W.put)
variable {U : ℝ → H →L[ℝ] H} {T : ℝ → V →L[ℝ] V}
  {h a e f : ℝ}
variable (A : Clock U) (B : Clock T)
  (unitU : ∀ t, adjoint (U t) = U (-t))
  (unitT : ∀ t, adjoint (T t) = T (-t))
  (c : Continuous (fun t => ‖W.out (U t) (T t)‖))
  (p : 0 < h) (ha : 0 ≤ a) (sm : a ≤ 1/8)
  (angle : ∀ s, 0 ≤ s → s ≤ h → ‖T s-1‖ ≤ 1/8)
  (score : 4 * ∫ t in -h..h, ‖W.out (U t) (T t)‖^2 ≤ h*a^2)
  (step : ‖W.C (U h)-T h‖ ≤ e)

include orth A B unitU unitT c p ha sm angle score step

theorem calibrate : W.Delay U T h a e where
  small := B.short
  large := A.short
  sum := A.product
  add := B.product
  time := p
  scale := ha
  size := sm
  fast := angle
  leave := uniform A B c ha p score
  enter t := by
    rw [reverse orth,unitU,unitT,span]
    simpa only [abs_neg] using uniform A B c ha p score (-t)
  symmetric t := by
    rw [← unitU t,← unitT t,reverseC orth]
  data := step

/-- Observable projections from one accurate measurement, one fixed step
and the integrated squared discrepancy of translation. -/
theorem all_dates {Q : Test H} {P : Test V} (atZero : ‖W.C Q.op - P.op‖ ≤ f)
    (t : ℝ) :
    ‖W.C (U t*Q.op*U (-t))-T t*P.op*T (-t)‖ ≤
       2*(32*a^2+2*e)*(span h t)^2 + f + 4*a*span h t*Real.sqrt f +
       2*a^2*(span h t)^2 :=
  (calibrate orth A B unitU unitT c p ha sm angle score step).question
    (projection orth atZero) t

end Copy
end ModularTime.Drift

