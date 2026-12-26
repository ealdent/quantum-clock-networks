import ClockFlow.SnapshotRead
import Mathlib.Analysis.Matrix.Order

/-! Use coefficient matrices for pure states of two registers.
Their squared length is the sum of the entry probabilities. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}

def weight (M : Matrix I J ℂ) := (trace (Mᴴ*M)).re

theorem weight_cast (M : Matrix I J ℂ) :
    (weight M : ℂ)=trace (Mᴴ*M) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg).2

theorem weight_nonneg (M : Matrix I J ℂ) : 0≤weight M :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg).1

theorem weight_zero : weight M=0 ↔ M=0 := by
  rw [← trace_conjTranspose_mul_self_eq_zero_iff,← weight_cast,Complex.ofReal_eq_zero]

theorem weight_positive : 0<weight M ↔ M≠0 :=
  (lt_iff_le_and_ne).trans (by rw [ne_comm,ne_eq,weight_zero]; exact and_iff_right (weight_nonneg _))

theorem weight_sum (M : Matrix I J ℂ) : weight M=∑ i, ∑ j, Complex.normSq (M i j) := by
  apply Complex.ofReal_injective
  rw [weight_cast,Matrix.trace,sum_comm (s:=univ) (t:=univ) (f:=fun i j => Complex.normSq (M i j))]
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,starRingEnd_apply]

theorem weight_scale (z : ℂ) (M : Matrix I J ℂ) :
    weight (z • M)=Complex.normSq z * weight M := by
  simp only [weight_sum,Matrix.smul_apply,smul_eq_mul,map_mul,mul_sum]

theorem weight_ortho (h : Mᴴ*N=0) : weight (M+N)=weight M+weight N := by
  have q : Nᴴ*M=0 := by simpa using congrArg Matrix.conjTranspose h
  simp [weight,Matrix.add_mul,Matrix.mul_add,h,q]

theorem weight_sub (h : Mᴴ*N=0) : weight (M-N)=weight M+weight N := by
  have q : Nᴴ*M=0 := by simpa using congrArg Matrix.conjTranspose h
  simp [weight,Matrix.sub_mul,Matrix.mul_sub,h,q]

end ClockFlow.Tag
