import Formal.ClockShellSignIsometry

/-!
A common basis match still rules out an advantage when adversarial frames must exactly conserve energy. Pull the continuous decision function back along the embedding and extend the adverse logical frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}

def Allowed (L : Y → ℝ) (W : Mat Y) :=
  BasisChange W ∧ Commute (Epoch.law L) W

def read (E : Matrix Y X ℂ) (M : Operator (I → Y)) (A : I → Mat X) :=
  RayFrame.read M (fun i => FrameShell.send E (A i))

theorem continuous (E : Matrix Y X ℂ) (M : Operator (I → Y)) :
    Continuous (read E M) := by
  have p : Continuous (fun A : I → Mat X => fun i => FrameShell.send E (A i)) := by
    refine continuous_pi fun i => ?_
    have t : Continuous (fun A : I → Mat X => A i) := continuous_apply i
    exact ((continuous_const (y:=E)).matrix_mul t).matrix_mul (continuous_const (y:=Eᴴ))
  exact (read_continuous M).comp p

theorem lift (e : Iso E) (f : I → X → ℂ) (U : Mat X) (M : Operator (I → Y)) :
    RayFrame.read M (view (record E f) (FrameShell.extension E U)) =
      read E M (view f U) := by
  unfold read
  congr 1
  funext i
  rw [view,record,← projector,FrameShell.on_image e,view]

theorem adverse (e : Iso E) (k : Shell E L r) (p : RayFrame.Same f g) (M : Operator (I → Y)) :
    ∃ W, Allowed L W ∧ RayFrame.chance M (record E f) (record E g) W ≤ 1/2 := by
  obtain ⟨U,u,b⟩ := RayFrame.obstruction p (continuous E M)
  refine ⟨_,⟨FrameShell.extended e u,FrameShell.law k U⟩,?_⟩
  rw [RayFrame.chance,RayFrame.rate,lift e,lift e]
  exact b

end ClockNetwork.ShellSign
