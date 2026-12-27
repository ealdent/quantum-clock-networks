import Formal.ClockUnitaryClockShell

/-!
Translate one system only. For every initial density matrix and every real delay the joint state is stationary and both source marginals are unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

open FrameShell (send keepLeft keepRight)

def source (C : Model U) (A : Mat X) (t : ℝ) :=
  ExchangeRead.shifted (localLaw C) (FrameShell.send (embed C) A) t

theorem phase_action (F : X → ℝ) (A : Mat X) (t : ℝ) :
    ExchangeRead.shifted F A t = changeBasis (phases F t) A := by
  ext i j
  rw [changeBasis,phases,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

theorem translate (C : Model U) (A : Mat X) (t : ℝ) :
    source C A t = FrameShell.send (embed C) (changeBasis (drive C t) A) := by
  rw [source,phase_action,FrameShell.send,changeBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,
    relative,Matrix.mul_assoc _ A,Matrix.mul_assoc,Matrix.mul_assoc A,
    ← Matrix.conjTranspose_mul,relative]
  simp only [FrameShell.send,changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def Physical (C : Model U) (A : Mat X) (t : ℝ) :=
  State (source C A t) ∧ ExchangeRead.Stationary (total C) (source C A t) ∧
    keepLeft (source C A t) = keepLeft (FrameShell.send (embed C) A) ∧
    keepRight (source C A t) = keepRight (FrameShell.send (embed C) A)

theorem physical (C : Model U) (p : State A) (t : ℝ) : Physical C A t := by
  refine ⟨?_,?_,FrameShell.marginals (F:=C.F) (G:=partner C) (FrameShell.confined (shell C) A) t⟩
  · rw [translate]
    exact FrameShell.state (encoded C) (FrameShell.valid_frame (unitary C.valid C.F t) p)
  rw [translate]
  exact FrameShell.confined (shell C) _

theorem sampled (C : Model U) (A : Mat X) (n : ℕ) :
    source C A n = FrameShell.send (embed C) (changeBasis (U^n) A) ∧
    source C A (-(n:ℝ)) = FrameShell.send (embed C) (changeBasis (Uᴴ^n) A) := by
  rw [translate,translate,(samples C n).1,(samples C n).2]
  exact ⟨rfl,rfl⟩

end ClockNetwork.UnitaryClock
