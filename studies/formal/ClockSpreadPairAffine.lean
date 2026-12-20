import Formal.ClockSpreadPairRays

/-!
Adding a real scalar multiple of the identity to any Hermitian factor does not affect the imaginary trace. Real rescalings multiply it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

def blend (a b : ℝ) (A : Mat Z) := b • (1 : Mat Z) + (a-b) • A

omit [Fintype Z] in
theorem herm (p : A.IsHermitian) (a b : ℝ) : (blend a b A).IsHermitian := by
  unfold blend Matrix.IsHermitian
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,p.eq,
    Matrix.conjTranspose_one,star_trivial,star_trivial]

theorem shift (a b : ℝ) (F : Z → ℝ) (A : Mat Z) (t : ℝ) :
    shifted F (blend a b A) t = blend a b (shifted F A t) := by
  have p := FrameOrder.unit F t
  let U := FrameOrder.evolution F t
  have e : U * U.conjTranspose = 1 := Matrix.mul_eq_one_comm.mp p
  rw [← FrameOrder.moved,← FrameOrder.moved,blend,blend,changeBasis,mul_add,add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,mul_one,e]
  rfl

theorem pair (p : A.IsHermitian) (q : B.IsHermitian) : (A*B).trace.im = 0 := by
  have t := CycleSpread.reverse p q (Matrix.isHermitian_one (n:=Z) (α:=ℂ))
  rw [CycleSpread.imag,CycleSpread.imag,mul_one,mul_one,Matrix.trace_mul_comm B A] at t
  linarith

theorem first (p : B.IsHermitian) (q : C.IsHermitian) (a b : ℝ) (A : Mat Z) :
    imag (blend a b A) B C = (a-b) * imag A B C := by
  rw [CycleSpread.imag,blend,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.smul_mul,one_mul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,Complex.add_im,Complex.real_smul,Complex.real_smul,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul,pair p q,mul_zero,zero_add]
  rfl

theorem three (p : A.IsHermitian) (q : B.IsHermitian) (r : C.IsHermitian)
    (a b c u v w : ℝ) :
    imag (blend a u A) (blend b v B) (blend c w C) = (a-u)*(b-v)*(c-w)*imag A B C := by
  rw [first (herm q b v) (herm r c w),CycleSpread.rotate,first p (herm q b v),
    CycleSpread.rotate,first r p,CycleSpread.rotate]
  ring

end ClockNetwork.SpreadPair
