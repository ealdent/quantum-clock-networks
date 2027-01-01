import ClockFlow.TagSuite

/-! Certain disagreement exactly characterizes interchange of the
two answers on every occupied branch. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I] [DecidableEq J]
open scoped MatrixOrder

theorem complementary (p : IsStarProjection P) (q : IsStarProjection Q) (M : Matrix I J ℂ) :
    gap P Q M + gap (1-P) Q M = weight M := by
  rw [gap_probability p,gap_probability p.one_sub,sub_sub_cancel]
  linarith only [split_left p M,split_right q (P*M),split_right q ((1-P)*M)]

theorem dichotomy (p : IsStarProjection P) (q : IsStarProjection Q)
    (k : complete K) (M : Matrix I J ℂ) :
    report P Q M K + report (1-P) Q M K = weight M := by
  rw [report,report,← sum_add_distrib]
  simp_rw [complementary p q]
  exact all_weight k _

omit [DecidableEq J] in
theorem certain [Nonempty I] (p : IsStarProjection P) (k : complete K) :
    report P P (bell I) K=1 ↔ ∀ l, (1-P)*K l=K l*P := by
  have b := dichotomy p p k (bell I)
  rw [bell_unit] at b
  rw [← b,eq_comm,add_eq_left,report,sum_eq_zero_iff_of_nonneg (show ∀ l ∈ univ, 0 ≤ gap (1-P) P (K l*bell I) from fun _ _ => weight_nonneg _)]
  simp only [mem_univ,forall_const,gap_zero,bell,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul]
  exact forall_congr' fun _ => smul_right_inj (by
    unfold factor
    exact inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity)))

end ClockFlow.Tag
