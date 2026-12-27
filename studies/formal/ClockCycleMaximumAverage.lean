import Formal.ClockThreeSymmetrySix

/-!
A mixture of conjugates of an effect has valid expectations on every positive matrix. Some actual orientation does no better on any specified signed difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (Root omega sector)
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

def Valid (M : Mat Z) :=
  ∀ X : Mat Z, X.PosSemidef → (M * X).trace.re ∈ Set.Icc (0:ℝ) X.trace.re

theorem testValue (A B : Mat Z) : probability (op B) A = (A*B).trace.re := by
  change (mat (op B)*A).trace.re = _
  rw [BinarySign.matrix,Matrix.trace_mul_comm]

theorem lower (m : M ∈ mixes G (mat T)) (h : Effect T) (X : Mat Z)
    (p : X.PosSemidef) : 0 ≤ (M * X).trace.re := by
  have t : probability (op X) M = (M * X).trace.re := by
    change (mat (op X) * M).trace.re = _
    rw [BinarySign.matrix,Matrix.trace_mul_comm]
  rw [← t]
  apply UnitaryAverage.guarantee m
  intro U _
  have a := (Frozen.interval (p.conjTranspose_mul_mul_same U) h).1
  change 0 ≤ (mat (op X) * changeBasis U (mat T)).trace.re
  rw [BinarySign.matrix,changeBasis,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle,
    ← mul_assoc U.conjTranspose X,Matrix.trace_mul_comm]
  exact a

theorem allowed (g : Actions G) (m : M ∈ mixes G (mat T)) (h : Effect T) : Valid M := by
  intro X p
  refine ⟨lower m h X p,?_⟩
  have t : probability (op (-X)) M = -(M * X).trace.re := by
    change (mat (op (-X)) * M).trace.re = _
    rw [BinarySign.matrix,Matrix.trace_mul_comm,mul_neg,Matrix.trace_neg,Complex.neg_re]
  apply neg_le_neg_iff.mp
  rw [← t]
  apply UnitaryAverage.guarantee m
  intro U r
  have a := (Frozen.interval (p.conjTranspose_mul_mul_same U) h).2
  rw [Matrix.trace_mul_cycle,Matrix.mul_eq_one_comm.mp (g.preserves _ r),one_mul] at a
  change -_ ≤ (mat (op (-X)) * changeBasis U (mat T)).trace.re
  rw [BinarySign.matrix,neg_mul,Matrix.trace_neg,Complex.neg_re,neg_le_neg_iff,
    changeBasis,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle,← mul_assoc U.conjTranspose X,Matrix.trace_mul_comm]
  exact a

end ClockNetwork.CycleMaximum
