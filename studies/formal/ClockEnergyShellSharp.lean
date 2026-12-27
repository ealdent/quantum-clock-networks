import Formal.ClockEnergyShellReadout

/-!
At every leakage between zero and one, a stationary
separable state with maximally mixed marginals attains
the sector bound for one fixed sharp detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}
open ToneRead
variable {τ : Mat Joint} {m : ℝ} {z : Bool → ℂ}

def mode (d : ℝ) (j : Bool) : ℂ := if j then 0 else (min d (1-d):ℝ)

theorem region {d : ℝ} (p : d ∈ Set.Icc (0:ℝ) 1) :
    SeparableClock.Region (1-d) (mode d) := by
  have a : 0 ≤ 1-d := sub_nonneg.mpr p.2
  have b := le_min p.1 a
  have e : min d (1-d) ≤ 1/2 := by
    linarith [min_le_left d (1-d),min_le_right d (1-d)]
  simp only [SeparableClock.Region,mode,if_true,Bool.false_eq_true,if_false,norm_zero,
    add_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b]
  refine ⟨?_,e,by linarith [min_le_left d (1-d)]⟩
  intro j
  cases j
  · simp [abs_of_nonneg b]
  simpa using a

theorem attain {d : ℝ} (p : d ∈ Set.Icc (0:ℝ) 1) :
    ∃ τ, State τ ∧ Separable τ ∧ SeparableClock.Quiet τ ∧
      Commute (totalLaw levels partner) τ ∧ leakage levels partner 0 τ = d ∧
      selected channel τ levels partner 0 0 -
        selected channel τ levels partner 0 Real.pi = min d (1-d) ∧
      ∀ s, clicks channel τ levels s = selected channel τ levels partner 0 s := by
  obtain ⟨τ,⟨h,k,a⟩,b,f⟩ := SeparableClock.realize 2 (region p)
  rw [← matrix] at k
  refine ⟨τ,h,b,a,k,?_,?_,fun s => (channel_response h s).1.trans
    (channel_response h s).2.symm⟩
  · rw [calibrated h f]
    ring
  rw [(channel_response h 0).2,(channel_response h Real.pi).2,f,f]
  simp [SeparableClock.wave,DualTone.speed,mode,Complex.mul_re,(components _).1]
  ring

end ClockNetwork.EnergyShell
