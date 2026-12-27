import Formal.ClockCycleSpreadReflection

/-!
Complementing a projection changes the sign but leaves the absolute imaginary trace unchanged. Rotate all three roles to obtain six bounds.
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

theorem rotate (A B C : Mat Z) : imag A B C = imag C A B := by
  rw [imag,imag,Matrix.trace_mul_cycle]

theorem reverse (p : A.IsHermitian) (q : B.IsHermitian) (r : C.IsHermitian) :
    imag B A C = -imag A B C := by
  rw [rotate B A C]
  change (CycleProbe.phase C B A).im = -(CycleProbe.phase A B C).im
  rw [CycleProbe.reverse p q r,Complex.conj_im]

theorem one_sided (p : Proj A) (q : Proj B) (r : C.PosSemidef) :
    4*imag A B C ≤ C.trace.re := by
  let W := flip A + Complex.I • flip B
  have k := DateRisk.nonneg_trace (r.mul_mul_conjTranspose_same W)
  rw [Matrix.trace_mul_cycle,show W.conjTranspose * W = _ from norm_form p q,
    add_mul,add_mul,one_mul,Matrix.smul_mul,sub_mul,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul,Complex.add_re,Complex.add_re,
    Complex.mul_re,Complex.sub_im] at k
  have b : (4*Complex.I).re = 0 := by norm_num
  have d : (4*Complex.I).im = 4 := by norm_num
  rw [b,d,zero_mul] at k
  have e := reverse p.1 q.1 r.isHermitian
  unfold imag at e ⊢
  linarith

theorem quarter (p : Proj A) (q : Proj B) (r : C.PosSemidef) :
    4 * |imag A B C| ≤ C.trace.re := by
  have f := one_sided q p r
  rw [reverse p.1 q.1 r.isHermitian] at f
  rw [← abs_of_pos (by norm_num : (0:ℝ)<4),← abs_mul,abs_le]
  exact ⟨by linarith,one_sided p q r⟩

theorem complement (p : Proj A) : Proj (1-A) := by
  refine ⟨Matrix.isHermitian_one.sub p.1,?_⟩
  rw [sub_mul,one_mul,mul_sub,mul_one,p.2,sub_self,sub_zero]

theorem side (p : Proj A) (q : Proj B) (r : Proj C) :
    4 * |imag A B C| ≤ min C.trace.re ((Fintype.card Z:ℝ) - C.trace.re) := by
  have h := quarter p q (positive (complement r))
  have u := reverse p.1 q.1 (Matrix.isHermitian_one (n:=Z) (α:=ℂ))
  rw [imag,imag,mul_one,mul_one,Matrix.trace_mul_comm B A] at u
  have t : (A*B).trace.im = 0 := by linarith
  rw [imag,mul_sub,mul_one,Matrix.trace_sub,Complex.sub_im,t,zero_sub,abs_neg,
    Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Complex.natCast_re] at h
  exact le_min (quarter p q (positive r)) h

end ClockNetwork.CycleSpread
