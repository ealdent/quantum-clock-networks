import Formal.ClockLampCutSupremum

/-!
The actual stationary pair works at all nonzero couplings. For
each prescribed margin, cutoff and parity the supremum agrees
with the 28-level full readout bound. Schedules can differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
open Onset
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

theorem stationary (hd : 2 ≤ d) :
    ∃ W : HiddenBit.Twins F K P b, HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ a : ℝ, a ≠ 0 →
        Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        IsLUB (LampOrbit.unrestricted B W a) (1/2+LampLimit.ceiling) ∧
        ∀ z r : ℝ, 0 ≤ r → ∀ early : Bool,
          IsLUB (attainable B W a z r early) (1/2+LampLimit.ceiling) := by
  obtain ⟨W,n,g⟩ := LampOrbit.stationary φ ψ Q s h k hd
  refine ⟨W,n,fun a j => ?_⟩
  obtain ⟨u,v,l,_⟩ := g a j
  have f := Offset.conserves Q s d
  have o : SymmetricOp F := lift_sym _ f.herm
  have m : SymmetricOp K := Offset.symmetric _ _ _ _
  exact ⟨u,v,l,fun z _ p early =>
    LampCut.limit B W o m (Offset.commutes _ _ _ f φ ψ).symm Storage.sharp j z p early l⟩

end ClockNetwork.LampCut
