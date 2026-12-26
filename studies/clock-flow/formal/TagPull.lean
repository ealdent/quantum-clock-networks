import ClockFlow.TagEffect

/-! A direct binary measurement on the original state.
The sum includes every outcome of the intervening instrument. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
open scoped MatrixOrder

def pull (K : L → Operator I) (F : Operator I) := ∑ l, (K l)ᴴ*F*K l

theorem pull_positive (h : 0 ≤ F) (K : L → Operator I) : 0 ≤ pull K F :=
  sum_nonneg fun _ _ => nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same _)

theorem pull_complement [DecidableEq I] (k : complete K) (F : Operator I) :
    pull K (1-F)=1-pull K F := by
  simp only [pull,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sum_sub_distrib]
  rw [show ∑ l, (K l)ᴴ*K l=1 from k]

theorem pull_effect [DecidableEq I] (k : complete K) (f : F ∈ Set.Icc 0 1) :
    pull K F ∈ Set.Icc 0 1 := by
  refine ⟨pull_positive f.1 K,sub_nonneg.mp ?_⟩
  rw [← pull_complement k]
  exact pull_positive (sub_nonneg.mpr f.2) _

theorem pull_commute (a : A.IsHermitian) (k : ∀ l, Commute A (K l))
    (f : Commute A F) : Commute A (pull K F) := by
  apply Commute.sum_right
  intro l _
  have t : Commute A (K l)ᴴ := (adjoint_test (X:=K l) (Y:=A)
    (by rw [a.eq]; exact (k l).symm)).symm
  exact (t.mul_right f).mul_right (k l)

theorem pull_trace (R F : Operator I) (K : L → Operator I) :
    (trace (R*pull K F)).re=∑ l, (trace (channel (K l) R * F)).re := by
  rw [pull,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro l _
  rw [channel,← Matrix.mul_assoc R,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end ClockFlow.Tag
