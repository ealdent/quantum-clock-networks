import Formal.ClockFrameShellLocal

/-!
Three independently prepared stationary clocks are shifted locally, then placed in one common physical frame. This is exactly the encoded logical experiment.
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

def bundle (F : X → ℝ) (A : Mat X) (s t : ℝ) (L : Mat (Lab X)) :=
  CycleProbe.copies (changeBasis L (lab F A t)) (changeBasis L (lab F A (t+s)))
    (changeBasis L (lab F A (t+2*s)))

def rate (M : Operator (Three (Lab X))) (F : X → ℝ) (A : Mat X) (s t : ℝ)
    (L : Mat (Lab X)) :=
  (probability M (bundle F A s t L) + 1 - probability M (bundle F A (-s) t L))/2

def Relates (F : X → ℝ) (L : Mat (Lab X)) (U : Mat X) :=
  ∀ B, changeBasis L (send (includeAt F) B) = send (includeAt F) (changeBasis U B)

theorem samples (h : Relates F L U) (A : Mat X) (s t : ℝ) :
    bundle F A s t L = send (triple (includeAt F))
      (changeBasis (ThreeSymmetry.parallel U) (FrameOrder.run F A s t)) := by
  rw [bundle,translate,translate,translate,h,h,h,FrameOrder.run,ports]

theorem stable (p : Binary F) (g : State A) (h : Valid F L) (s t : ℝ) :
    State (bundle F A s t L) ∧
      ExchangeRead.Stationary (CycleProbe.total (energy F)) (bundle F A s t L) := by
  obtain ⟨u,v⟩ := all p h
  rw [samples (U:=inner F L) v]
  exact ⟨state (isometry (encoded F)) (valid_frame
    ((ThreeSymmetry.actions X).preserves _ ⟨_,u,rfl⟩) (FrameOrder.ready g _ _ _)),
    confined (total (shell p)) _⟩

theorem lower (h : Relates F L U) (T : Operator (Three X)) (A : Mat X) (s t : ℝ) :
    rate (meter (triple (includeAt F)) T) F A s t L = FrameOrder.rate T F A s t U := by
  rw [rate,samples h,samples h,correct (isometry (encoded F)),correct (isometry (encoded F))]
  rfl

theorem upper (h : Relates F L U) (M : Operator (Three (Lab X))) (A : Mat X) (s t : ℝ) :
    rate M F A s t L = FrameOrder.rate (pull (triple (includeAt F)) M) F A s t U := by
  rw [rate,samples h,samples h,probability_eq,probability_eq]
  rfl

end ClockNetwork.FrameShell
