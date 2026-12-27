import Formal.ClockOddScoreSharp

/-!
Compress any laboratory effect to the encoded subspace. Extend the adverse logical basis to a conserving laboratory unitary acting trivially on the complement.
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

theorem extension (r : Iso E) (f : Fin 3 → X → ℂ) (V : Mat X) :
    changeBasis (ThreeSymmetry.parallel (FrameShell.extension E V))
      (source (record E f)) =
    FrameShell.send (FrameShell.triple E) (changeBasis (ThreeSymmetry.parallel V) (source f)) := by
  simp only [source,bundle,ThreeSymmetry.changes,FrameShell.three,ShellSign.record,
    ← ShellSign.projector,FrameShell.on_image r]

theorem compare (r : Iso E) (f g : Fin 3 → X → ℂ) (V : Mat X) (M : Operator (Fin 3 → Y)) :
    RayFrame.chance M (record E f) (record E g) (FrameShell.extension E V) =
    CycleMaximum.contest (FrameShell.pull (FrameShell.triple E) (FrameShell.pull (link Y) M))
      (source f) (source g) V := by
  rw [compressed,CycleMaximum.contest,extension r,extension r,FrameShell.probability_eq,
    FrameShell.probability_eq]
  rfl

theorem adverse {L : Y → ℝ} (r : Iso E) (w : FrameShell.Shell E L a)
    (h : Normal f) (b : Normal g) (e : Mirror f g) {N : Operator (Fin 3 → Y)} (t : Effect N) :
    ∃ W, Allowed L W ∧ RayFrame.chance N (record E f) (record E g) W ≤ points (edge f) := by
  have p := FrameShell.valid (FrameShell.isometry r) (FrameShell.valid (iso Y) t)
  obtain ⟨V,v,z⟩ := (logical h b e).2 _ p
  exact ⟨_,⟨FrameShell.extended r v,FrameShell.law w V⟩,by rw [compare r];exact z⟩

end ClockNetwork.OddScore
