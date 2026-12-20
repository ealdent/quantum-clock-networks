import Formal.ClockHiddenBitSeparate

/-!
Certify both local restrictions and the joint readout on the same
pair. No hypothesis about a spatial decomposition of the test is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Storage Witness
include s h k
variable (a : ℝ)
theorem exchange (hd : 2 ≤ d) (j : a ≠ 0) :
    ∃ W : Twins (free G d) (prepTerm φ ψ Q) (lamp d (Bank d X)) (Register.total d δ),
      let U := Stationary.attach φ ψ Q h k W.u
      let V := Stationary.attach φ ψ Q h k W.v
      LocalEquals U V ∧ Same (joined (Apparatus.system φ ψ Q a) 0) U V ∧
      Same (joined 0 (counter Spectrum.levels a)) U V ∧
      Eigen (taggedLaw φ ψ Q a) (Register.total d δ) U ∧
      Eigen (taggedLaw φ ψ Q a) (Register.total d δ) V ∧
      ∃ T, Effect T ∧ Commute (taggedLaw φ ψ Q a) T ∧ mean T U = 1 ∧ mean T V = 0 := by
  obtain ⟨W⟩ := clock φ ψ Q s h k hd
  have r : SymmetricOp (prepTerm φ ψ Q) := Offset.symmetric _ _ _ _
  have c : Commute (Apparatus.system φ ψ Q a) (prepTerm φ ψ Q) :=
    (Offset.commutes _ _ _ (Offset.conserves Q s d) φ ψ).symm.add_left
      ((Commute.refl _).smul_left (a:ℂ))
  let B := Stationary.bands φ ψ Q h k
  obtain ⟨T,m,t,g⟩ := light φ ψ Q a s h k
  exact ⟨W,W.equal.local_eq B r,(W.full a j).left_energy B (system_herm φ ψ Q a s) c,
    W.equal.right_energy B r j,tag_energy φ ψ Q a s h k W.first,
    tag_energy φ ψ Q a s h k W.second,T,m,t,(g _).trans W.on,(g _).trans W.off⟩

end ClockNetwork.HiddenBit
