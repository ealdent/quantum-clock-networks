import Formal.ClockBatchReadEffect

/-!
Changing coordinates by a bijection between finite bases preserves positivity, probabilities and energy blocks.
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

def relabel (e : X ≃ Y) (M : Operator Y) :=
  op ((mat M).submatrix e e)

theorem legal (e : X ≃ Y) (h : Effect M) : Effect (relabel e M) := by
  apply contract ((positive h).submatrix e)
  have g := (other h).submatrix e
  have d : (1 - mat M).submatrix e e = 1 - (mat M).submatrix e e := by
    rw [Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,Matrix.submatrix_one_equiv]
  rwa [d] at g

theorem transports (e : X ≃ Y) (w : F = G ∘ e) (c : Commute (Epoch.law G) (mat M)) :
    Commute (Epoch.law F) (mat (relabel e M)) := by
  rw [relabel,BinarySign.matrix,w]
  apply Epoch.diagonal_law
  exact fun i j p => Epoch.stationary c (e i) (e j) p

theorem born (e : X ≃ Y) (M : Operator Y) (σ : Mat Y) :
    probability (relabel e M) (σ.submatrix e e) = probability M σ := by
  change (mat (relabel e M) * _).trace.re = (mat M * σ).trace.re
  rw [relabel,BinarySign.matrix,Matrix.submatrix_mul_equiv]
  exact congrArg Complex.re (Equiv.sum_comp e fun i => (mat M * σ) i i)

end ClockNetwork.BatchRead
