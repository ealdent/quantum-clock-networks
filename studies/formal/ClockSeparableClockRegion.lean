import Formal.ClockSeparableClockWeights

/-!
Full characterization for the specified detector. The
sufficient preparations have exactly the stationary and
local properties of the entangled source, even though
necessity allows every separable state.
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

def Physical (r : ℝ) (ρ : Mat Joint) : Prop :=
  State ρ ∧ Commute (LinearMap.toMatrix' (totalLaw r)) ρ ∧ Quiet ρ

theorem five (r x y : ℝ) (i : Fin 5) : Build r (masses i) (modes5 x y i) := by
  fin_cases i
  · have e : levelMass (true,true) = 1/4 := by norm_num [levelMass,budget]
    simpa [masses,modes5,e] using corners (true,true) r x y
  · simpa [masses,modes5,levelMass,budget] using corners (true,false) r x y
  · simpa [masses,modes5,levelMass,budget] using corners (false,true) r x y
  · exact idle r
  exact dark r

theorem build (r : ℝ) (g : Region m z) : Build r m z :=
  interpolate (laws g) (five r (z false).arg (z true).arg) (mass_total ..) (amplitudes m z)

theorem realize (r : ℝ) (g : Region m z) :
    ∃ ρ, Physical r ρ ∧ Separable ρ ∧ Fits r ρ m z := by
  obtain ⟨ρ,h,a,b,e⟩ := build r g
  exact ⟨ρ,⟨state_of_separable h,stationary a r,quiet a b⟩,h,e⟩

theorem classification (d : 0 < r) (m : ℝ) (z : Bool → ℂ) :
    ((∃ ρ, Separable ρ ∧ Fits r ρ m z) ↔ Region m z) ∧
    ((∃ ρ, Physical r ρ ∧ Separable ρ ∧ Fits r ρ m z) ↔ Region m z) := by
  constructor
  · refine ⟨?_,fun g => ?_⟩
    · rintro ⟨ρ,h,e⟩
      exact necessary d e h
    obtain ⟨ρ,_,a,b⟩ := realize r g
    exact ⟨ρ,a,b⟩
  refine ⟨?_,realize r⟩
  rintro ⟨ρ,_,h,e⟩
  exact necessary d e h

end ClockNetwork.SeparableClock
