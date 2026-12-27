import Formal.ClockLampProfileClosure

/-!
One fixed physical pair gives the sharp profile region at all
nonzero couplings. Exact interior points and the entire closure
have a finite reading count bound, independent of accuracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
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

open LampLimit

theorem stationary (hd : 2 ≤ d) :
    ∃ W : HiddenBit.Twins F K P b, HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ a : ℝ, a ≠ 0 →
        Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
        IsLUB (LampOrbit.unrestricted B W a) (1/2+LampLimit.ceiling) ∧
        ∀ (n : ℕ) (z r q : ℝ), 0 ≤ r → q < LampLimit.ceiling →
          (∀ v : Fin (n+1) → ℝ, (∑ i, v i) = 0 → amount v < LampLimit.ceiling →
            Has B W a z r q v) ∧
          closure {v : Fin (n+1) → ℝ | Has B W a z r q v} =
            {v | Allowed LampLimit.ceiling v} := by
  obtain ⟨W,k',g⟩ := LampOrbit.stationary φ ψ Q s h k hd
  refine ⟨W,k',fun a j => ?_⟩
  obtain ⟨u,v,l,_⟩ := g a j
  have f := Offset.conserves Q s d
  have o : SymmetricOp F := lift_sym _ f.herm
  have m : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Sharp P := Storage.sharp
  have c : Commute F K := (Offset.commutes _ _ _ f φ ψ).symm
  exact ⟨u,v,l,fun n z _ _ w e =>
    ⟨fun _ b' t => interior B W o m c p l j z w b' t e,
      region B W o m c p l j z w LampLimit.strict.1 e n⟩⟩

end ClockNetwork.LampProfile
