import Formal.ClockEnergyShellExample

/-!
The first dial channel at zero setting is itself a
conserved sharp test. Its full click probability equals
the joint probability of a click in the chosen shell.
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

theorem conserved_channel :
    Storage.Sharp channel ∧ Commute (totalLaw levels partner) (LinearMap.toMatrix' channel) := by
  refine ⟨ToneRead.test_sharp _,?_⟩
  rw [matrix]
  change _ * _ = _ * _
  rw [← LinearMap.toMatrix'_mul,← LinearMap.toMatrix'_mul]
  exact congrArg _ (ToneRead.invariant 2 false).eq

theorem test_vector (s : ℝ) (v : Joint → ℂ) :
    let d := delay (Y:=Site) levels s
    let t := detector 2 false s
    mean channel (d*v) = mean t v ∧
      mean channel (part (shell levels partner 0) d*v) = mean t v := by
  let d := delay (Y:=Site) levels s
  have e : d*v = twist 2 s v := by
    funext i
    exact (ToneRead.action ..).symm
  have a : back encode (part (shell levels partner 0) d*v) = back encode (d*v) := by
    rw [SeparableClock.extract,SeparableClock.extract]
    funext i
    simp [SeparableClock.code,part,matching]
  change mean channel (d*v) = _ ∧ mean channel (part _ d*v) = _
  constructor
  · rw [e,mean,mean,ToneRead.detector,pull_form]
    rfl
  rw [mean,mean,ToneRead.detector,pull_form,channel,ToneRead.test,Stationary.lifted_form,
    Stationary.lifted_form,a,e]

theorem channel_response (h : State τ) (s : ℝ) :
    clicks channel τ levels s = BinaryStates.probability (detector 2 false s) τ ∧
    selected channel τ levels partner 0 s = BinaryStates.probability (detector 2 false s) τ := by
  obtain ⟨v,rfl,e⟩ := trace_ensemble h
  rw [selected,clicks,integrate,integrate]
  change _ = BinaryStates.probability _ (SeparableClock.density _ v) ∧
    _ = BinaryStates.probability _ (SeparableClock.density _ v)
  rw [SeparableClock.integrate]
  exact ⟨sum_congr rfl fun i _ => congrArg _ (test_vector s (v i)).1,
    sum_congr rfl fun i _ => congrArg _ (test_vector s (v i)).2⟩

end ClockNetwork.EnergyShell
