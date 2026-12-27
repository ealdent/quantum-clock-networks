import Formal.ClockOddScoreMirror

/-!
Lift a sharp optimal triple test to the list coordinates used for physical stationary clocks. It works for every common basis, even if that basis mixes total energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

theorem ports (f : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.joint (view f U) = FrameShell.send (link X)
      (changeBasis (ThreeSymmetry.parallel U) (source f)) := by
  rw [joint_eq,source,bundle,bundle,ThreeSymmetry.changes]
  rfl

theorem readout (T : Operator (Three X)) (f g : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.chance (FrameShell.meter (link X) T) f g U = CycleMaximum.contest T (source f) (source g) U := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,ports,ports,
    FrameShell.correct (iso X),FrameShell.correct (iso X)]
  rfl

theorem compressed (M : Operator (Fin 3 → X)) (f g : Fin 3 → X → ℂ) (U : Mat X) :
    RayFrame.chance M f g U =
      CycleMaximum.contest (FrameShell.pull (link X) M) (source f) (source g) U := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,ports,ports,
    FrameShell.probability_eq,FrameShell.probability_eq]
  rfl

theorem sharp (r : Iso E) (h : Normal f) (b : Normal g) (e : Mirror f g) :
    ∃ M, Storage.Sharp M ∧ Fits M ∧ ∀ W, BasisChange W →
      RayFrame.chance M (ShellSign.record E f) (ShellSign.record E g) W = points (edge f) := by
  obtain ⟨T,k,u,j⟩ := (encode r h b e).1
  have a := FrameShell.sharp (iso Y) k
  exact ⟨_,a,⟨Storage.yes_effect a,preserves u⟩,fun W w => (readout _ _ _ _).trans (j W w)⟩

end ClockNetwork.OddScore
