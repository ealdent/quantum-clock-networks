import Formal.ClockFlatClockActive

/-!
A matched finite ladder gives a physical example for
every requested copy threshold d ≥ 2. Both local
spectra are nonnegative and the joint energy is d−1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def first (d : ℕ) (i : Fin d) : ℝ := i.val
def second (d : ℕ) (i : Fin d) : ℝ := (d : ℝ) - 1 - i.val

theorem spectra (d : ℕ) (i : Fin d) :
    0 ≤ first d i ∧ 0 ≤ second d i ∧ first d i + second d i = (d:ℝ)-1 := by
  have l : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  unfold first second
  exact ⟨by positivity,by linarith,by ring⟩

theorem every (d : ℕ) (p : 2 ≤ d) :
    State (clock (Fin d)) ∧
    Commute (totalLaw (first d) (second d)) (clock (Fin d)) ∧
    (clock (Fin d)).rank + 1 = d ∧
    Quadrature.Changes (first d) (clock (Fin d)) ∧
    ¬EnergyShell.Separable (clock (Fin d)) ∧
    ∀ n, Achievable (EnergyShell.energy (first d) (second d))
      (ExchangeRead.localFreq (first d)) (clock (Fin d)) n ↔ d ≤ n := by
  have g (i : Fin d) := (spectra d i).2.2
  have e : first d ⟨0,by omega⟩ ≠ first d ⟨1,by omega⟩ := by simp [first]
  have u := law g e
  rw [Fintype.card_fin] at u
  exact ⟨u.1,u.2.1,u.2.2.1,(joint g e).1,(joint g e).2.1,u.2.2.2⟩

end ClockNetwork.FlatClock
