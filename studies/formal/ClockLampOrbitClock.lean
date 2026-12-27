import Formal.ClockLampOrbitPhysical

/-!
Fix one pair for the entire family of nonzero couplings
and all cutoffs. Either subsystem by itself is blind. With
the prescribed clock and lamp the sharp value is a supremum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
open Onset LampLimit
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
        IsLUB (unrestricted B W a) (1/2+LampLimit.ceiling) ∧
        (∀ z, IsLUB (before B W a z) (1/2+LampLimit.ceiling)) ∧
        ∀ (A : Type) (_ : Fintype A) (R : Rule levels a A) (v : ℝ),
          v ∈ readings R B W → v + anchor R * LampLimit.price ≤ 1/2+LampLimit.ceiling := by
  obtain ⟨D⟩ := HiddenBit.physical_block φ ψ Q h k hd
  obtain ⟨α,β,o⟩ := LampLimit.setting
  have g := Offset.conserves Q s d
  have f : SymmetricOp F := lift_sym _ g.herm
  have r : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Storage.Sharp P := Storage.sharp
  let W := twins D f r o
  refine ⟨W,W.equal.local_eq B r,?_⟩
  intro a j
  have m (A : Type) [Fintype A] (R : Rule levels a A) : classified B W α β A R := by
    have v := payment D B r o R p f
    refine ⟨?_,LampLimit.upper o R,v,?_⟩
    · rw [exact_scores R B W f r (Offset.commutes _ _ _ g φ ψ).symm p]
      exact optimal D B r o R p f
    intro i z
    have l := mul_pos (anchor_pos R z) (lt_trans (by norm_num) price_bounds.1)
    linarith
  have t := LampOrbit.sharp B W j o @m
  refine ⟨tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,
    (t 0).2,fun z => (t z).1,?_⟩
  intro A y R v w
  exact (add_le_add ((m A R).1.2 w) le_rfl).trans (m A R).2.2.1

end ClockNetwork.LampOrbit
