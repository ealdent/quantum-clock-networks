import Formal.ClockLampLimitWave

/-!
A schedule-independent upper bound. Any decoder using the
returned time and the binary lamp has at most the stated
advantage. It depends on the amplitude vectors alone.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]
variable {I : Type} [Fintype I] {E : I → ℝ} {a : ℝ}

def edge (u v : I → ℂ) := Real.sqrt (weight u ^ 2 - Complex.normSq (overlapSum u v))

def gapAt (E : I → ℝ) (a : ℝ) (u v : I → ℂ) (t : ℝ) :=
  Complex.normSq (pulse u (dial E a t)) - Complex.normSq (pulse v (dial E a t))

def advantage (R : Rule E a A) (u v : I → ℂ) :=
  (∑ i, R.prob i * |gapAt E a u v (R.time i)|)/2

variable (R : Rule E a A) (u v : I → ℂ)

theorem limit (h : weight v = weight u) : advantage R u v ≤ edge u v := by
  have e := estimate R.prob (sample R u) (sample R v) (fun i => (R.positive i).le)
    (LampLimit.norm R u) ((LampLimit.norm R v).trans h)
  rw [gram] at e
  exact e

theorem decoder {p n : Results A} (b : ∀ i, ∑ j, p i j = R.prob i)
    (d : ∀ i, ∑ j, n i j = R.prob i)
    (m : ∀ i, diff p n i = R.prob i * gapAt E a u v (R.time i)) :
    IsGreatest {s | ∃ f, admissible f ∧ LampDecision.score (LampDecision.joint p) (LampDecision.joint n) f = s}
      (1/2 + advantage R u v) := by
  have v' : LampDecision.value (diff p n) = 1/2 + advantage R u v := by
    simp only [LampDecision.value,advantage,m,abs_mul,abs_of_pos (R.positive _)]
  rw [← v']
  exact LampDecision.lamp R.total b d

end ClockNetwork.LampLimit
