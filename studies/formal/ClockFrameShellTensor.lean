import Formal.ClockFrameShellLift

/-!
Apply the same encoding to each sample separately. Their physical energies add, and the embedded input is exactly the physical tensor product.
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

def triple (V : Matrix Y X ℂ) := (V ⊗ₖ V) ⊗ₖ V

theorem tensor (p : Iso V) (q : Iso W) : Iso (V ⊗ₖ W) := by
  unfold Iso at *
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,p,q]
  exact (UnitaryAverage.both X Z).symm

theorem isometry (p : Iso V) : Iso (triple V) := tensor (tensor p p) p

omit [Fintype X] [Fintype Y] in
theorem total {E : Y → ℝ} {r : ℝ} (p : Shell V E r) :
    Shell (triple V) (CycleProbe.total E) (3*r) := by
  intro y x t
  simp only [triple,Matrix.kroneckerMap_apply,mul_ne_zero_iff] at t
  rw [CycleProbe.total,p _ _ t.1.1,p _ _ t.1.2,p _ _ t.2]
  ring

omit [Fintype Y] [Fintype K] in
theorem separate (V : Matrix Y X ℂ) (W : Matrix K Z ℂ) (A : Mat X) (D : Mat Z) :
    send (V ⊗ₖ W) (A ⊗ₖ D) = send V A ⊗ₖ send W D := by
  simp only [send,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

omit [Fintype Y] in
theorem three (V : Matrix Y X ℂ) (A B C : Mat X) :
    send (triple V) (CycleProbe.copies A B C) = CycleProbe.copies (send V A) (send V B) (send V C) := by
  rw [triple,CycleProbe.copies,CycleProbe.copies,separate,separate]

omit [Fintype Y] in
theorem ports (V : Matrix Y X ℂ) (A B C U : Mat X) :
    send (triple V) (changeBasis (ThreeSymmetry.parallel U) (CycleProbe.copies A B C)) =
      CycleProbe.copies (send V (changeBasis U A)) (send V (changeBasis U B))
        (send V (changeBasis U C)) := by
  rw [ThreeSymmetry.changes,three]

end ClockNetwork.FrameShell
