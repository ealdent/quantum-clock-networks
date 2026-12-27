import Formal.ClockCycleProbeTrace

/-!
Each cube root gives a sharp, conserving yes or no test. A cycle acts on the selected subspace by the conjugate root.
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

def Root (a : ℂ) := a * conj a = 1 ∧ conj a * conj a = a

def sector (Z : Type) [Fintype Z] (a : ℂ) :=
  (3:ℂ)⁻¹ • ((1 : Mat (Three Z)) + a • cycle Z + conj a • (cycle Z * cycle Z))

theorem symmetric (Z : Type) [Fintype Z] (a : ℂ) : (sector Z a).IsHermitian := by
  have b : (cycle Z*cycle Z).conjTranspose = cycle Z := by
    rw [← adjoint,Matrix.conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian sector
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,b,adjoint]
  simp only [Complex.star_def,map_inv₀,map_ofNat,starRingEnd_self_apply]
  rw [add_right_comm]

theorem eigen (Z : Type) [Fintype Z] (h : Root a) : cycle Z * sector Z a = conj a • sector Z a := by
  rw [sector,Matrix.mul_smul,mul_add,mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,
    ← mul_assoc,cube,smul_comm (conj a),smul_add (conj a),smul_add (conj a),
    smul_smul (conj a),smul_smul (conj a),
    h.2,mul_comm (conj a) a,h.1,one_smul]
  module

theorem projects (Z : Type) [Fintype Z] (h : Root a) : sector Z a * sector Z a = sector Z a := by
  conv_lhs => lhs;rw [sector]
  rw [Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc,eigen Z h,Matrix.mul_smul,eigen Z h,smul_smul,smul_smul,h.1,h.2,
    one_smul,smul_smul,h.1,one_smul]
  module

def test (Z : Type) [Fintype Z] (a : ℂ) := op (sector Z a)

theorem projection (h : A.IsHermitian) (p : A*A=A) : Storage.Sharp (op A) := by
  refine ⟨BinarySign.symmetric h,fun v => ?_⟩
  rw [op,← Matrix.toLin'_mul_apply,p]

theorem sharp (Z : Type) [Fintype Z] (h : Root a) : Storage.Sharp (test Z a) :=
  projection (symmetric Z a) (projects Z h)

theorem legal (F : Z → ℝ) (a : ℂ) :
    Commute (Epoch.law (total F)) (mat (test Z a)) := by
  rw [test,BinarySign.matrix,sector]
  have t := conserved F
  exact (((Commute.one_right _).add_right (t.smul_right _)).add_right
    ((t.mul_right t).smul_right _)).smul_right _

end ClockNetwork.CycleProbe
