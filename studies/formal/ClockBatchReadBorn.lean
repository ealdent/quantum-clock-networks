import Formal.ClockBatchReadBranch

/-!
On independent input blocks the Born rule for the joint detector gives the classical branching probabilities exactly.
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

theorem real (h : A.PosSemidef) (p : ρ.PosSemidef) :
    (A*ρ).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A*ρ).trace = _
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,p.1.eq,h.1.eq,
    Matrix.trace_mul_comm]

theorem evaluate (g : Effect T) (h : State ρ) (M N : Operator Y) (σ : Mat Y) :
    probability (branch T M N) (ρ ⊗ₖ σ) =
      probability T ρ * probability M σ + (1-probability T ρ) * probability N σ := by
  have l := real (positive g) h.positive
  have r := real (other g) h.positive
  change (mat (branch T M N) * _).trace.re =
    (mat T * ρ).trace.re * (mat M * σ).trace.re +
      (1-(mat T * ρ).trace.re) * (mat N * σ).trace.re
  rw [branch,BinarySign.matrix,add_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.trace_add,Matrix.trace_kronecker,Matrix.trace_kronecker,
    Complex.add_re,Complex.mul_re,Complex.mul_re,l,r,zero_mul,zero_mul,
    sub_zero,sub_zero,sub_mul,one_mul,Matrix.trace_sub,h.normalized,Complex.sub_re,Complex.one_re]

end ClockNetwork.BatchRead
