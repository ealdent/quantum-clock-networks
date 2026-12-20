import Formal.ClockFrameOrderTwo

/-!
The imaginary trace of three projections is at most one quarter of the trace of any one of them. Two Hermitian reflections supply the factor four.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {a b c d : ℝ}

def Proj (A : Mat Z) := A.IsHermitian ∧ A*A=A

def imag (A B C : Mat Z) := (A*B*C).trace.im

def flip (A : Mat Z) := 1 - (2:ℂ) • A

theorem positive (p : Proj A) : A.PosSemidef := by
  have h := DateRisk.form p.1
  rwa [p.2] at h

theorem adj (p : Proj A) : (flip A).IsHermitian := by
  unfold flip Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,p.1.eq]
  norm_num

theorem square (p : Proj A) : flip A * flip A = 1 := by
  rw [flip,sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,p.2]
  module

theorem norm_form (p : Proj A) (q : Proj B) :
    let W := flip A + Complex.I • flip B
    W.conjTranspose * W =
      1 + 1 + (4 * Complex.I) • (A*B - B*A) := by
  dsimp only
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,(adj p).eq,(adj q).eq,
    Complex.star_def,Complex.conj_I,add_mul,mul_add,mul_add,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,square p,square q,
    smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  simp only [flip,sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

end ClockNetwork.CycleSpread
