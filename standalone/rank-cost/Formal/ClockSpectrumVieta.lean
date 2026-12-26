import Formal.ClockSpectrumFactors

/-!
A short deflation argument records the sum and sum of squares of a
complete ordered root list. It starts with a monic quadratic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def q2 (a b t : ℝ) := t^2 + a*t + b
def q3 (a b c t : ℝ) := t^3 + a*t^2 + b*t + c
def q4 (a b c d t : ℝ) := t^4 + a*t^3 + b*t^2 + c*t + d
def q5 (a b c d e t : ℝ) := t^5 + a*t^4 + b*t^3 + c*t^2 + d*t + e

theorem quadratic (a b x y : ℝ) (h : x < y) (u : q2 a b x=0) (v : q2 a b y=0) :
    (∀ t, q2 a b t=0 ↔ t=x ∨ t=y) ∧ x+y = -a ∧ x^2+y^2 = a^2-2*b := by
  have f (t : ℝ) : q2 a b t = (t-x)*(t+a+x) := by
    unfold q2 at *
    linear_combination u
  rw [f] at v
  have g := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr (ne_of_gt h))
  refine ⟨?_,by linarith,?_⟩
  · intro t
    rw [f, mul_eq_zero,sub_eq_zero,show t+a+x=t-y by linarith,sub_eq_zero]
  unfold q2 at u
  linear_combination 2*u + (y-a-x)*g

end ClockNetwork.Spectrum
