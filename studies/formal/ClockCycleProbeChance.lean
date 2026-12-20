import Formal.ClockCycleProbeSector

/-!
A yes frequency determines a real quadrature of the cyclic trace. The formula survives simultaneous isometries.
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

def read (a : ℂ) (A B C : Mat Z) :=
  probability (test Z a) (copies A B C)

theorem identity (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) (a : ℂ) :
    (sector Z a * copies A B C).trace =
      ((copies A B C).trace + ↑(2 * (a * phase A B C).re)) / (3:ℂ) := by
  rw [sector,Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,forward,backward h g k,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    ← map_mul,add_assoc,Complex.add_conj,div_eq_mul_inv,mul_comm]

theorem chance (h : State A) (g : State B) (k : State C) (a : ℂ) :
    read a A B C = (1 + 2 * (a * phase A B C).re)/3 := by
  change (mat (op (sector Z a)) * copies A B C).trace.re = _
  rw [BinarySign.matrix,
    identity h.positive.isHermitian g.positive.isHermitian k.positive.isHermitian,
    (state h g k).normalized]
  norm_num [Complex.div_re]

theorem unchanged (h : State A) (g : State B) (k : State C)
    (u : U.conjTranspose * U = 1) (a : ℂ) :
    read a (changeBasis U A) (changeBasis U B) (changeBasis U C) = read a A B C := by
  have t {D : Mat Z} (d : State D) : State (changeBasis U D) := by
    refine ⟨d.positive.mul_mul_conjTranspose_same U,?_⟩
    rw [changeBasis,Matrix.trace_mul_cycle,u,one_mul,d.normalized]
  rw [chance (t h) (t g) (t k),chance h g k,invariant u]

end ClockNetwork.CycleProbe
