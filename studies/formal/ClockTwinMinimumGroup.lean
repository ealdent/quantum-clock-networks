import Formal.ClockTwinMinimumMean

/-!
Use logical unitaries as the adversary's compact frame group. The observer may still exploit every degree of freedom in the physical laboratory.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}

abbrev Frame (X : Type) [Fintype X] := ↥(unitary (Mat X))

scoped instance compact (X : Type) [Fintype X] : CompactSpace (Frame X) := by
  apply isCompact_iff_compactSpace.mp
  have h : (unitary (Mat X) : Set (Mat X)) = {U | BasisChange U} := by
    ext U
    exact Matrix.mem_unitaryGroup_iff'
  rw [h]
  exact UnitaryAverage.bases X

scoped instance topological (X : Type) [Fintype X] : IsTopologicalGroup (Frame X) := by
  haveI : ContinuousInv (Frame X) :=
    ⟨by
      change Continuous (fun u : Frame X => (⟨star u.val,(u⁻¹).property⟩:Frame X))
      exact (continuous_subtype_val.star).subtype_mk _⟩
  exact IsTopologicalGroup.mk

def inverse (u : Frame X) : Mat X := u⁻¹.val

theorem continuous : Continuous (@inverse X _) := continuous_inv.subtype_val

theorem valid (u : Frame X) : BasisChange (inverse u) :=
  Matrix.mem_unitaryGroup_iff'.mp (u⁻¹).property

def create {U : Mat X} (b : BasisChange U) : Frame X :=
  ⟨U,Matrix.mem_unitaryGroup_iff'.mpr b⟩

theorem translated (v : BasisChange U) (u : Frame X) :
    inverse ((create v)⁻¹*u) = inverse u * U := by
  rw [inverse,mul_inv_rev,inv_inv]
  rfl

def shown (f : I → X → ℂ) (u : Frame X) := RayFrame.view f (inverse u)

omit [Fintype I] in
theorem displayed (f : I → X → ℂ) : Continuous (shown f) := by
  refine continuous_pi fun i => ?_
  exact (continuous.mul (continuous_const (y:=ray (f i)))).mul continuous.matrix_conjTranspose

omit [Fintype I] in
theorem translate {f g : I → X → ℂ} (h : RayFrame.Same f g) :
    ∃ w : Frame X, ∀ u : Frame X, shown f (w*u) = shown g u := by
  obtain ⟨V,v,y⟩ := h
  refine ⟨(create v)⁻¹,fun u => ?_⟩
  funext i
  rw [shown,shown,translated,RayFrame.view,RayFrame.view,OddFlip.compose,y]

end ClockNetwork.TwinMinimum
