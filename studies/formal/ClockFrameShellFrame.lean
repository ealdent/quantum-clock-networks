import Formal.ClockFrameShellTensor

/-!
A unitary change of the logical frame extends by identity to a genuine energy-conserving unitary on the larger physical space.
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

def extension (V : Matrix Y X ℂ) (U : Mat X) :=
  1 - send V 1 + send V U

omit [Fintype Y] in
theorem adjoint (V : Matrix Y X ℂ) (U : Mat X) :
    (send V U).conjTranspose = send V U.conjTranspose := by
  rw [send,send,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem extended (p : Iso V) (u : BasisChange U) : BasisChange (extension V U) := by
  rw [BasisChange,extension,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,adjoint,adjoint,Matrix.conjTranspose_one]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,product p,
    show U.conjTranspose * U = 1 from u]
  abel

theorem on_image (p : Iso V) (A U : Mat X) :
    changeBasis (extension V U) (send V A) = send V (changeBasis U A) := by
  rw [changeBasis,changeBasis,extension,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,adjoint,adjoint,Matrix.conjTranspose_one]
  rw [add_mul,sub_mul,one_mul,product p,one_mul,sub_self,zero_add,product p,mul_add,
    mul_sub,mul_one,product p,mul_one,sub_self,zero_add,product p]

theorem law {E : Y → ℝ} {r : ℝ} (g : Shell V E r) (U : Mat X) :
    Commute (Epoch.law E) (extension V U) :=
  ((Commute.one_right _).sub_right (Epoch.diagonal_law (confined g 1))).add_right
    (Epoch.diagonal_law (confined g U))

theorem valid_frame (u : BasisChange U) (p : State A) : State (changeBasis U A) :=
  state (V:=U) u p

end ClockNetwork.FrameShell
