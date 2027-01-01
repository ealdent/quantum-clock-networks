import ClockFlow.ShiftHalf
import ClockFlow.BasisProbability

/-! For any sharp repeat test and a basis input its probability of
disagreement is an average of squared chords. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

theorem column_weight (M : Operator I) (j : I) :
    Tag.weight (M*ray j)=∑ i, Complex.normSq (M i j) := by
  rw [Tag.weight_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single j]
  · simp [ray]
  · intro a _ h
    simp [ray,h]
  simp

theorem comm_entry (u : I → ℂ) (P : Operator I) (i j : I) :
    (diagonal u*P-P*diagonal u) i j =
      ((u i-u j)/2)*Answer.reflect P i j := by
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Answer.reflect,two_smul,Matrix.sub_apply,
    Matrix.add_apply]
  by_cases q : i=j
  · rw [q]
    ring
  rw [one_apply_ne q]
  ring

theorem average_gap {P : Operator I} (p : IsStarProjection P) (u : I → ℂ) (j : I) :
    disagree P (diagonal u) (ray j) =
      ∑ i, Complex.normSq ((u i-u j)/2) * Complex.normSq (Answer.reflect P i j) := by
  have g : ray j*(ray j)ᴴ=ray j := by
    rw [show (ray j)ᴴ=ray j from (marked j).isSelfAdjoint]
    exact (marked j).isIdempotentElem
  rw [← g,split_sign p,column_weight]
  simp only [comm_entry,map_mul]

end ClockFlow.Shifts
