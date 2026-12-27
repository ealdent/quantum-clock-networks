import Formal.ClockBatchReadEffect

/-!
Conditionally choosing a test on a separate block gives one valid joint effect that conserves the sum of the two energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}

def branch (T : Operator X) (M N : Operator Y) : Operator (X × Y) :=
  op (mat T ⊗ₖ mat M + (1-mat T) ⊗ₖ mat N)

theorem valid (g : Effect T) (h : Effect M) (k : Effect N) : Effect (branch T M N) := by
  apply contract ((tensor (positive g) (positive h)).add (tensor (other g) (positive k)))
  have b : 1 - (mat T ⊗ₖ mat M + (1-mat T) ⊗ₖ mat N) =
      mat T ⊗ₖ (1-mat M) + (1-mat T) ⊗ₖ (1-mat N) := by
    rw [sub_eq_iff_eq_add,add_add_add_comm,← Matrix.kronecker_add,
      ← Matrix.kronecker_add,sub_add_cancel,sub_add_cancel,← Matrix.add_kronecker,
      add_sub_cancel,Matrix.one_kronecker_one]
  rw [Subsingleton.elim (fun a b : X × Y => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (X × Y)),b]
  exact (tensor (positive g) (other h)).add (tensor (other g) (other k))

def jointEnergy (F : X → ℝ) (G : Y → ℝ) (z : X × Y) := F z.1 + G z.2

theorem steady (h : Commute (Epoch.law F) A) (g : Commute (Epoch.law G) B) :
    Commute (Epoch.law (jointEnergy F G)) (A ⊗ₖ B) := by
  apply Epoch.diagonal_law
  intro x y p
  rw [Matrix.kroneckerMap_apply,mul_ne_zero_iff] at p
  exact congrArg₂ (· + ·) (Epoch.stationary h _ _ p.1) (Epoch.stationary g _ _ p.2)

theorem conserved (g : Commute (Epoch.law F) (mat T)) (h : Commute (Epoch.law G) (mat M))
    (k : Commute (Epoch.law G) (mat N)) :
    Commute (Epoch.law (jointEnergy F G)) (mat (branch T M N)) := by
  rw [branch,BinarySign.matrix]
  exact (steady g h).add_right (steady ((Commute.one_right _).sub_right g) k)

end ClockNetwork.BatchRead
