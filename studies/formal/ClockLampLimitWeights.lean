import Formal.ClockLampLimitReadout

/-!
A rational enclosure of the five exact spectral residues.
Only monotonicity of positive powers and the verified algebraic
root intervals enter these bounds.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate

theorem powers {n : ℕ} {t : ℝ} (l : leftEnd n ≤ t) (u : t ≤ leftEnd (n+1)) (k : ℕ) :
    leftEnd n ^ k ≤ t ^ k ∧ t ^ k ≤ leftEnd (n+1) ^ k := by
  have g : 0 ≤ leftEnd n := by unfold leftEnd; positivity
  exact ⟨pow_le_pow_left₀ g l k,pow_le_pow_left₀ (g.trans l) u k⟩

theorem bounds {n : ℕ} {t : ℝ} (d : leftEnd n ≤ t) (e : t ≤ leftEnd (n+1)) :
    (5*(leftEnd n)^4-48*(leftEnd (n+1))^3+153*(leftEnd n)^2-184*leftEnd (n+1)+64 ≤
      HiddenBit.slope t) ∧
    (HiddenBit.slope t ≤
      5*(leftEnd (n+1))^4-48*(leftEnd n)^3+153*(leftEnd (n+1))^2-184*leftEnd n+64) ∧
    ((leftEnd n)^4-11*(leftEnd (n+1))^3+41*(leftEnd n)^2-59*leftEnd (n+1)+24 ≤ minor t) ∧
    (minor t ≤ (leftEnd (n+1))^4-11*(leftEnd n)^3+41*(leftEnd (n+1))^2-59*leftEnd n+24) := by
  have p := powers d e 2
  have q := powers d e 3
  have r := powers d e 4
  unfold HiddenBit.slope minor
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end ClockNetwork.LampLimit
