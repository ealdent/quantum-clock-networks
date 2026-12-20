import Formal.ClockLampLimitPeak

/-!
Pick the stationary preparations once. Then vary the
complete schedule, the conserved implementation and the
classical postprocessing. Only the observed records are used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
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

def classified {Y : Type} [Fintype Y] {F' K' P' : Operator Y} {e a : ℝ}
    (bands : Bands K' levels) (W : HiddenBit.Twins F' K' P' e)
    (α β : ℂ) (A : Type) [Fintype A] (R : Rule levels a A) :=
  IsGreatest (readings R bands W) (best R α β) ∧ best R α β ≤ 1/2+ceiling ∧
    best R α β + anchor R * price ≤ 1/2+ceiling ∧
    (∀ i, R.time i = 0 → best R α β < 1/2+ceiling)

theorem clock (hd : 2 ≤ d) (a : ℝ) :
    ∃ (W : HiddenBit.Twins F K P b) (α β : ℂ), Setting α β ∧
      Eigen (taggedLaw φ ψ Q a) b (V W.u) ∧ Eigen (taggedLaw φ ψ Q a) b (V W.v) ∧
      HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ (A : Type) (_ : Fintype A) (R : Rule levels a A), classified B W α β A R := by
  obtain ⟨D⟩ := HiddenBit.physical_block φ ψ Q h k hd
  obtain ⟨α,β,o⟩ := setting
  have g := Offset.conserves Q s d
  have f : SymmetricOp F := lift_sym _ g.herm
  have r : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Sharp P := Storage.sharp
  let W := twins D f r o
  refine ⟨W,α,β,o,tag_energy φ ψ Q a s h k W.first,tag_energy φ ψ Q a s h k W.second,
    W.equal.local_eq B r,?_⟩
  intro A y R
  have v := payment D B r o R p f
  refine ⟨?_,upper o R,v,?_⟩
  · rw [exact_scores R B W f r (Offset.commutes _ _ _ g φ ψ).symm p]
    exact optimal D B r o R p f
  intro i z
  have l := mul_pos (anchor_pos R z) (lt_trans (by norm_num) price_bounds.1)
  linarith

end ClockNetwork.LampLimit
