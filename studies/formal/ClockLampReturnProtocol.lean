import Formal.ClockLampReturnHorizon
import Formal.ClockLampReturnClock

/-!
The same calibrated pair has an exact isolated peak and
arbitrarily close replicas of its whole response at remote
shifts. Both curves belong to the adaptive question class.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit Spectrum Storage Selection Reservoir Stationary
open scoped ComplexConjugate
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "K" => prepTerm φ ψ Q
local notation "P" => lamp d (Bank d X)
local notation "B" => Stationary.bands φ ψ Q h k
local notation "b" => Register.total d δ
local notation "V" => Stationary.attach φ ψ Q h k
include s h k

theorem physical (hd : 2 ≤ d) :
    ∃ (W : HiddenBit.Twins F K P b) (α β : ℂ), HiddenBit.LocalEquals (V W.u) (V W.v) ∧
      ∀ a : ℝ, a ≠ 0 → Calibrated α β a ∧
        (∀ r, ∃ U D : Question a, ∀ t, U.yes t = response 1 1 a (t+r) ∧
          D.yes t = response α β a (t+r)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ τ > M, ∀ t : ℝ,
          |difference α β a (t+τ) - difference α β a t| ≤ ε := by
  obtain ⟨W,α,β,q,j⟩ := LampReturn.stationary φ ψ Q s h k hd
  refine ⟨W,α,β,q,fun a l => ?_⟩
  obtain ⟨_,_,C,T,g⟩ := j a l
  have i : SymmetricOp K := Offset.symmetric _ _ _ _
  have p : Effect P := Storage.yes_effect Storage.sharp
  have m (r : ℝ) : ∃ U D : Question a, ∀ t, U.yes t = response 1 1 a (t+r) ∧
      D.yes t = response α β a (t+r) := by
    refine ⟨measure B i a b r W.u W.one p,measure B i a b r W.v W.two p,fun t => ?_⟩
    obtain ⟨_,_,d,e,_,f⟩ := g (t+r)
    exact ⟨(f W.u).symm.trans d,(f W.v).symm.trans e⟩
  refine ⟨C,m,fun ε v M => ?_⟩
  have u : 0 < ε/2 := half_pos v
  obtain ⟨τ,w,f⟩ := (remote a u M).2
  obtain ⟨U,D,y⟩ := m 0
  simp only [add_zero] at y
  refine ⟨τ,w,fun t => ?_⟩
  have r := abs_le.mp (U.stable u f t)
  have n := abs_le.mp (D.stable u f t)
  rw [difference,difference,← (y _).1,← (y _).1,← (y _).2,← (y _).2,abs_le]
  constructor <;> linarith only [r,n]

end ClockNetwork.LampReturn
