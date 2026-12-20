import Formal.ClockLampOrderRevisit

/-!
Every complete time rule is itself a reachable phase pattern.
Multiplying the frequencies by an existing time preserves every
integer relation between them.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}

variable (R : Rule levels a A)

def phases : Pattern A (Fin 28) where
  prob := R.prob
  positive := R.positive
  total := R.total
  z k := LampLimit.dial levels a (R.time k)
  unit k i := by simp [Complex.normSq_eq_norm_sq,LampLimit.dial,Density.mod_one]

theorem complete : (phases R).Complete := by
  intro i j m
  exact (LampLimit.impulse R i j).trans (if_neg m)

theorem reachable : Reachable a (phases R) := by
  intro k
  refine ⟨fun i => -(a*levels i)*R.time k,?_,?_⟩
  · intro n m
    simp only [← mul_assoc,← sum_mul,m,zero_mul]
  intro i
  simp only [phases,LampLimit.dial,rotation,Complex.ofReal_mul,mul_one,
    mul_assoc]

end ClockNetwork.LampOrder
