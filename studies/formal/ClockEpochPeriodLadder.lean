import Formal.ClockEpochPeriodScore

/-!
For the two-port sum the date count is one more than twice the span measured in grid steps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EpochPeriod
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandDetune ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s c : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {d r D m n : ℕ} {A B : Fin d → ℝ} {η : ℝ}
variable {i j : Z} {M : Operator (Z × Z)}


def count (d D : ℕ) := 2*(D*(d-1))+1

omit [Fintype X] in
theorem menu (a : Ladder A B η) (b : FiniteLadder.OnGrid A D) :
    Grid (Epoch.gather (ExchangeRead.localFreq (Y:=X) A)) D (count d D) := by
  have l (i : Fin d) : ∃ k : ℕ, (D:ℝ)*A i = k ∧ k ≤ D*(d-1) := by
    obtain ⟨k,e⟩ := b i
    have g := mul_le_mul_of_nonneg_left (SumCapacity.bound a i) (Nat.cast_nonneg (α:=ℝ) D)
    rw [e] at g
    exact ⟨k,e,by exact_mod_cast g⟩
  intro x
  obtain ⟨i,u,w⟩ := l x.1.1
  obtain ⟨j,t,q⟩ := l x.2.1
  refine ⟨⟨i+j,by unfold count;omega⟩,?_⟩
  simp [Epoch.gather,ExchangeRead.localFreq,mul_add,u,t]

omit [Fintype X] in
theorem ladder (a : Ladder A B η) (p : 0 < D) (b : FiniteLadder.OnGrid A D) (c : ℝ) :
    Epoch.Removes (Epoch.gather (ExchangeRead.localFreq (Y:=X) A))
      (fun k : Fin (count d D) => epoch D k + c) :=
  remove p (menu a b) c

end ClockNetwork.EpochPeriod
