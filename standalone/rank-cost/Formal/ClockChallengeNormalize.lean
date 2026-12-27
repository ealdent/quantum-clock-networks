import Formal.ClockChallengeGame

/-!
Turn each projected part into a unit input. A zero vector receives
zero sampling weight. Its assigned response never affects the result.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

open Witness
def amplitude (u : X → ℂ) : ℂ := (↑(Real.sqrt (weight u)) : ℂ)⁻¹
def unit (u : X → ℂ) := amplitude u • u

theorem amplitude_sq (u : X → ℂ) : Complex.normSq (amplitude u) = (weight u)⁻¹ := by
  rw [amplitude,map_inv₀,Complex.normSq_ofReal,← sq,Real.sq_sqrt (weight_nn u)]

theorem unit_weight (u : X → ℂ) (h : 0 < weight u) : weight (unit u) = 1 := by
  rw [unit,smul_mass,amplitude_sq,inv_mul_cancel₀ h.ne']

theorem evaluate (D : Reader H Y) (u : X → ℂ) : weight u * D.yes (unit u) = D.yes u := by
  rcases (weight_nn u).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact (le_antisymm ((D.range u).2.trans h.symm.le) (D.range u).1).symm
  have e : product (unit u) D.r.state = amplitude u • product u D.r.state :=
    (Universal.tensor X D.r.state).map_smul _ _
  rw [Reader.yes,e,scaled_mean,amplitude_sq,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  rfl

def piece (P : Operator X) (u : X → ℂ) (a : Bool) := if a then P u else u-P u

theorem correct (b : Sharp P) (u : X → ℂ) (a : Bool) :
    P (unit (piece P u a)) = if a then unit (piece P u a) else 0 := by
  unfold unit
  rw [map_smul]
  cases a <;> simp [piece,map_sub,b.twice]

end ClockNetwork.Challenge
