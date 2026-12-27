import Formal.ClockSeparableClockInterpolate

/-!
Five probabilities express any admissible triple as a
mixture. The first ticket carries both tones and is
needed only when the two contrasts sum to more than
the available diagonal mass.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

def weights (m a b : ℝ) : Fin 5 → ℝ :=
  let h := max 0 (a+b-m)
  ![4*h, 2*(a-h), 2*(b-h), m-a-b+h, 1-m-a-b-h]

def masses : Fin 5 → ℝ := ![1/4,1/2,1/2,1,0]
def modes5 (x y : ℝ) : Fin 5 → Bool → ℂ :=
  ![signals (true,true) x y,signals (true,false) x y,signals (false,true) x y,0,0]

theorem laws (g : Region m z) : Law (weights m ‖z false‖ ‖z true‖) := by
  obtain ⟨l,s,e⟩ := g
  have a := l false
  have b := l true
  have f := norm_nonneg (z false)
  have k := norm_nonneg (z true)
  constructor
  · intro i
    rcases le_total 0 (‖z false‖ + ‖z true‖ - m) with t|t
    · fin_cases i <;> simp [weights,max_eq_right t] <;> linarith
    fin_cases i <;> simp [weights,max_eq_left t] <;> linarith
  simp [weights,Fin.sum_univ_succ]
  ring

theorem mass_total (m a b : ℝ) :
    ∑ i, weights m a b i * masses i = m := by
  simp [weights,masses,Fin.sum_univ_succ]
  ring

theorem amplitudes (m : ℝ) (z : Bool → ℂ) (j : Bool) :
    (∑ i, (weights m ‖z false‖ ‖z true‖ i : ℂ) *
      modes5 (z false).arg (z true).arg i j) = z j := by
  apply Eq.trans _ (ToneRead.polar (z j))
  cases j <;>
    simp [weights,modes5,signals,component,budget,Fin.sum_univ_succ] <;> ring

end ClockNetwork.SeparableClock
