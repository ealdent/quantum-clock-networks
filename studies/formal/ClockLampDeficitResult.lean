import Formal.ClockLampDeficitNeighborhood

/-!
The local criterion also applies to any decoder on the
reported physical POVM. Vanishing deficit forces the probability
of the entire neighborhood to tend to zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {A : Type} [Fintype A] {a : ℝ} {α β : ℂ}
variable (o : Setting α β) (R : Rule levels a A)
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)
variable (p : Storage.Sharp P) (f : SymmetricOp F)
include D B s o p f

theorem budget (c : Commute F K) {x : ℝ} (h : x ∈ readings R B (twins D f s o)) :
    nearby R ≤ 600 * (1/2+ceiling-x) := by
  rw [exact_scores R B (twins D f s o) f s c p] at h
  have d := (LampLimit.optimal D B s o R p f).2 h
  linarith only [d,exclusion o R D B s p f]

theorem attain (c : Commute F K) :
    1/2+ceiling ∈ readings R B (twins D f s o) ↔
      ∀ i, errorAt α β a (R.time i) = 0 := by
  rw [exact_scores R B (twins D f s o) f s c p,← optimal_iff o]
  have g := LampLimit.optimal D B s o R p f
  exact ⟨fun d => le_antisymm (LampLimit.upper o R) (g.2 d),
    fun d => d ▸ g.1⟩

end ClockNetwork.LampDeficit
