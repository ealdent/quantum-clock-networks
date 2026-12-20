import Formal.ClockLampPathBalanced

/-!
The same stationary hidden pair exhibits the full cutoff
variation region and the two-convention optimum. The numeric
bracket is derived from the existing algebraic enclosure.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
open Onset LampProfile LampCut
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Stationary Reservoir FiniteDial
local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ
local notation "V" => Stationary.attach φ ψ Q h k
include s h k

open LampLimit

omit [Fintype X] [NeZero d] s h k in
theorem interval : 7001113065/10^10 < 1/2+LampLimit.ceiling/2 ∧
    1/2+LampLimit.ceiling/2 < 700111307/10^9 := by
  constructor <;> linarith only [LampLimit.bracket.1,LampLimit.bracket.2]

theorem stationary (hd : 2 ≤ d) :
    ∃ W : HiddenBit.Twins F K P b, HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ a : ℝ, a ≠ 0 →
        Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        (∀ (A : Type) (_ : Fintype A) (R : Rule levels a A) (l r : ℝ),
          accuracy B W R true l + accuracy B W R false r ≤ 1+LampLimit.ceiling) ∧
        ∀ z r q : ℝ, 0 ≤ r → q < LampLimit.ceiling →
          IsLUB (both B W a z r q) (1/2+LampLimit.ceiling/2) ∧
          ∀ n : ℕ, (∀ y : Fin n → ℝ, amount (step y) < LampLimit.ceiling →
            follows B W a z r q y) ∧
            closure {y : Fin n → ℝ | follows B W a z r q y} =
              {y | amount (step y) ≤ LampLimit.ceiling} := by
  obtain ⟨W,k',g⟩ := LampOrbit.stationary φ ψ Q s h k hd
  refine ⟨W,k',fun a j => ?_⟩
  obtain ⟨u,v,l,_⟩ := g a j
  have f := Offset.conserves Q s d
  have o : SymmetricOp F := lift_sym _ f.herm
  have m : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Sharp P := Storage.sharp
  have c : Commute F K := (Offset.commutes _ _ _ f φ ψ).symm
  exact ⟨u,v,fun _ _ R => tradeoff B W o m c p l.1 R,fun z _ _ w e =>
    ⟨common B W o m c p l j z w LampLimit.strict.1 e,fun n =>
      ⟨fun _ t => LampPath.interior B W o m c p l j z w t e,
        LampPath.region B W o m c p l j z w LampLimit.strict.1 e n⟩⟩⟩

end ClockNetwork.LampPath
