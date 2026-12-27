import Formal.ClockDensityRange

/-!
For every physical bank size at least two and either nonzero coupling,
one stationary encoded input gives every interior completion probability
at arbitrarily late relative times. The same input works for all these
probabilities and is exactly bright at zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
open Stationary Storage
local notation "S" => Space d (Bank d X)
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ

include s h k

theorem clock (hd : 2 ≤ d) {a : ℝ} (j : a ≠ 0) :
    ∃ u : S → ℂ, weight u = 1 ∧ Eigen (free G d) b u ∧ P u = u ∧
      Eigen (taggedLaw φ ψ Q a) b (Stationary.attach φ ψ Q h k u) ∧
      Repeats (fun t => mean P (Stationary.flow B a b t u)) := by
  obtain ⟨D⟩ := HiddenBit.physical_block φ ψ Q h k hd
  have r : SymmetricOp K := Offset.symmetric _ _ _ _
  exact ⟨startWord D,start_weight D,energy D,on D,
    tag_energy φ ψ Q a s h k (energy D),recurrent D B r Storage.sharp a b j⟩

end ClockNetwork.Density
