import Formal.ClockCycleProbeAction

/-!
The three-cycle reads a complex trace. Reversing the inputs conjugates it. No common choice of basis changes it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def phase (A B C : Mat Z) := (A*B*C).trace

theorem forward (A B C : Mat Z) : (cycle Z * copies A B C).trace = phase A B C := by
  have e : phase A B C = (B*(C*A)).trace := by
    rw [← mul_assoc,Matrix.trace_mul_cycle B C A,phase]
  rw [e]
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,step,copies,turn,
    Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem reverse (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) :
    phase C B A = conj (phase A B C) := by
  change _ = star (A*B*C).trace
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    h.eq,g.eq,k.eq,← mul_assoc,phase]

theorem backward (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) :
    (cycle Z * cycle Z * copies A B C).trace = conj (phase A B C) := by
  have m : (copies A B C).conjTranspose = copies A B C := by
    rw [copies,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,h.eq,g.eq,k.eq]
  rw [← forward]
  change _ = star (cycle Z * copies A B C).trace
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,m,adjoint,Matrix.trace_mul_comm]

def changeBasis (U A : Mat Z) := U * A * U.conjTranspose

theorem invariant (u : U.conjTranspose * U = 1) (A B C : Mat Z) :
    phase (changeBasis U A) (changeBasis U B) (changeBasis U C) = phase A B C := by
  have e (X : Mat Z) : U.conjTranspose * (U*X) = X := by rw [← mul_assoc,u,one_mul]
  unfold phase changeBasis
  simp only [mul_assoc,e]
  rw [Matrix.trace_mul_comm,mul_assoc,mul_assoc,mul_assoc,u,mul_one]

end ClockNetwork.CycleProbe
