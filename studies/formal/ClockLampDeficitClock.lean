import Formal.ClockLampDeficitAverage

/-!
The physical optimal score for a given schedule equals the
universal bound minus the mean squared residual. Test each
row separately for equality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {A : Type} [Fintype A] {a : ℝ} {α β : ℂ}
variable (o : Setting α β) (R : Rule levels a A)

abbrev first := amplitudes 1 1
abbrev second (α β : ℂ) := amplitudes α β

def errorAt (α β : ℂ) (a t : ℝ) := penalty (weight first) ceiling
    (overlapSum first (second α β))
    (pulse first (LampLimit.dial five a t)) (pulse (second α β) (LampLimit.dial five a t))

theorem valid (α β : ℂ) (a t : ℝ) : 0 ≤ errorAt α β a t :=
  nonnegative strict.1 (weight_nn _) _ _ _

include o in
theorem deficit :
    (∑ i, R.prob i * errorAt α β a (R.time i)) + best R α β = 1/2+ceiling := by
  rw [LampLimit.best,add_left_comm]
  exact congrArg (1/2 + ·) (average (restrict R).prob (sample (restrict R) first)
    (sample (restrict R) (second α β)) strict.1 (weight_nn _) (LampLimit.norm _ _)
    ((LampLimit.norm _ _).trans (shifted o)) (gram _ _ _) (square_value o))

include o in
theorem optimal_iff :
    best R α β = 1/2+ceiling ↔ ∀ i, errorAt α β a (R.time i) = 0 := by
  have d := deficit o R
  constructor
  · intro h
    have k : ∑ i, R.prob i * errorAt α β a (R.time i) = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (R.positive i).le (valid _ _ _ _))] at k
    exact fun i => (mul_eq_zero.mp (k i (mem_univ _))).resolve_left (R.positive i).ne'
  intro g
  simpa only [g,mul_zero,sum_const_zero,zero_add] using d

end ClockNetwork.LampDeficit
