import Formal.ClockFrameShellResult

/-!
Two physical samples in this same model cannot guarantee any direction advantage, even with an unrestricted detector on the full laboratory.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}
variable {L : Mat (Lab X)} {M : Operator (Three (Lab X))}

def pair (F : X → ℝ) (A : Mat X) (s t : ℝ) (L : Mat (Lab X)) :=
  changeBasis L (lab F A t) ⊗ₖ changeBasis L (lab F A (t+s))

def twoRate (M : Operator (Lab X × Lab X)) (F : X → ℝ) (A : Mat X) (s t : ℝ)
    (L : Mat (Lab X)) :=
  (probability M (pair F A s t L) + 1 - probability M (pair F A (-s) t L))/2

theorem two_inputs (h : Relates F L U) (A : Mat X) (s t : ℝ) :
    pair F A s t L = send (includeAt F ⊗ₖ includeAt F)
      (changeBasis (U ⊗ₖ U) (FrameOrder.twice F A s t)) := by
  rw [pair,translate,translate,h,h,FrameOrder.twice,UnitaryAverage.tensor_change,separate]

theorem two (p : Binary F) (A : Mat X) (s t : ℝ)
    (M : Operator (Lab X × Lab X)) :
    ∃ L, Valid F L ∧ twoRate M F A s t L ≤ 1/2 := by
  let T := pull (includeAt F ⊗ₖ includeAt F) M
  obtain ⟨U,u,b⟩ := FrameOrder.two F A s t T
  have a : Relates F (extension (includeAt F) U) U := fun B => on_image (encoded F) B U
  refine ⟨_,any p u,?_⟩
  rw [twoRate,two_inputs a,two_inputs a,probability_eq,probability_eq]
  exact b

theorem guess (F : X → ℝ) (A : Mat X) (s t : ℝ) (L : Mat (Lab X)) :
    twoRate (UnitaryAverage.blind (Lab X × Lab X)) F A s t L = 1/2 := by
  have e {Z : Type} [Fintype Z] (D : Mat Z) : probability (UnitaryAverage.blind Z) D = 0 := by
    rw [probability,UnitaryAverage.blind,op,LinearMap.toMatrix'_toLin',zero_mul,Matrix.trace_zero,
      Complex.zero_re]
  rw [twoRate,e,e,zero_add,sub_zero]

end ClockNetwork.FrameShell
