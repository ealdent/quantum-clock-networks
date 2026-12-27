import ClockFlow.RecallForm

/-! Use positivity at a single real linear combination to avoid an
invertibility requirement in the trace inequality. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

omit [DecidableEq I] in
theorem square (X Y : Operator I) (t s : ℝ) :
    weight (t • X-s • Y) =
      t^2*weight X+s^2*weight Y-2*t*s*pairing X Y := by
  rw [← diagonal_pair,difference,scaled,scaled,symmetric _ X,symmetric _ Y,
    difference,difference,scaled,scaled,scaled,scaled,symmetric Y X,
    diagonal_pair,diagonal_pair]
  ring

omit [DecidableEq I] in
theorem cauchy (X Y : Operator I) :
    pairing X Y ^ 2 ≤ weight X * weight Y := by
  by_cases z : X=0
  · simp [z,pairing,weight]
  have n := weight_nonneg (pairing X Y • X-weight X • Y)
  rw [square] at n
  apply le_of_mul_le_mul_left _ (weight_positive.mpr z)
  nlinarith

omit [DecidableEq I] in
theorem sum_value (X Y : Operator I) :
    weight (X+Y)=weight X+weight Y+2*pairing X Y := by
  rw [← diagonal_pair,together,symmetric _ X,symmetric _ Y,together,together,symmetric Y X,
    diagonal_pair,diagonal_pair]
  ring

omit [DecidableEq I] in
theorem sub_value (X Y : Operator I) :
    weight (X-Y)=weight X+weight Y-2*pairing X Y := by
  simpa using square X Y 1 1

omit [DecidableEq I] in
theorem sum_difference (X Y : Operator I) :
    weight (X+Y)*weight (X-Y)=(weight X+weight Y)^2-4*pairing X Y^2 := by
  rw [sum_value,sub_value]
  ring

end ClockFlow.Recall
