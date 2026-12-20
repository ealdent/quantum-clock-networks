import Formal.ClockQuadraticLadderLottery

/-!
Adding the same constant to all generator eigenvalues leaves the state unchanged. Use half the range of the detunings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


def move (F : Z → ℝ) (x : ℝ) (i : Z) := F i - x

omit [Fintype Z] in
theorem scalar (F : Z → ℝ) (ρ : Mat Z) (x t : ℝ) :
    ExchangeRead.shifted (move F x) ρ t = ExchangeRead.shifted F ρ t := by
  ext i j : 1
  simp only [ExchangeRead.entry,ExchangeRead.angle,move,sub_sub_sub_cancel_right]

omit [Fintype Z] in
theorem twins (F : Z → ℝ) (ρ : Mat Z) (x t s : ℝ) (f : Bool) :
    ExchangeRead.twins (move F x) ρ t s f = ExchangeRead.twins F ρ t s f := by
  rw [ExchangeRead.twins,scalar,scalar]
  rfl

theorem center {U : Bool → Operator (Z × Z)} (x : ℝ) (v : Safe U (move F x) ρ τ s θ δ) :
    Safe U F ρ τ s θ δ := by
  simpa only [PhaseAccuracy.Safe,Abstain.answer,twins] using v

theorem lifted {U : Bool → Operator (Z × Z)} {W G : Z → ℝ}
    (h : State ρ) (a : BandRead.TwoReader W F ρ s θ U)
    (u : ∀ i, G i-F i ∈ Set.Icc (δ-ε) (δ+ε))
    (p : ε*(2*τ+|s|) ∈ Set.Icc 0 (π/2)) :
    Safe U G ρ τ s θ (ε*(2*τ+|s|)) := by
  have g (i : Z) : |move G δ i - F i| ≤ ε := by
    rw [abs_le,move]
    obtain ⟨e,t⟩ := u i
    constructor <;> linarith
  have b : PhaseAccuracy.exposure 0 ε τ s = ε*(2*τ+|s|) := by
    rw [PhaseAccuracy.exposure,mul_zero,zero_add]
  have y := PhaseAccuracy.readout h a g
    (show ∀ i, |(0:Z → ℝ) i| ≤ 0 by simp) (τ:=τ) (b.symm ▸ p)
  rw [PhaseAccuracy.none,b] at y
  exact center δ y

end ClockNetwork.Horizon
