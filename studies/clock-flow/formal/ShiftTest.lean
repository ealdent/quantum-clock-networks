import ClockFlow.ShiftSector

/-! All fixed-use experiments are blind exactly when each occupied
joint sector has one phase, even on the initially empty rows in that sector. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

theorem hidden_diagonal :
    hidden (charges e) R (diagonal u) ↔
      ∀ i j, same e i j → occupied R j → u i=u j := by
  constructor
  · rintro h i j q ⟨k,m⟩
    have a := congrArg (fun T : Operator I => T i k) (test_iff.mp (h (one_link q)))
    dsimp only at a
    rw [Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul,
      single_mul_apply_same,single_mul_apply_same,diagonal_mul,one_mul,one_mul] at a
    exact mul_right_cancel₀ m a
  intro h A a
  apply test_iff.mpr
  ext i k : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [diagonal_mul,mul_diagonal]
  by_cases t : A i j=0
  · simp [t]
  by_cases y : R j k=0
  · simp [y]
  rw [h i j (entries.mp a _ _ t) ⟨k,y⟩,mul_comm (u j) (A i j)]

theorem equal_diagonal :
    equalOnSource (charges e) R (diagonal u) (diagonal v) ↔
      ∀ i j, same e i j → occupied R j → u i=v i := by
  constructor
  · rintro h i j q ⟨k,m⟩
    have a := congrArg (fun T : Operator I => T i k) (h _ (one_link q))
    dsimp only at a
    rw [Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul,diagonal_mul,
      single_mul_apply_same,one_mul] at a
    exact mul_right_cancel₀ m a
  intro h A a
  ext i k : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [diagonal_mul,diagonal_mul]
  by_cases t : A i j=0
  · simp [t]
  by_cases y : R j k=0
  · simp [y]
  rw [h i j (entries.mp a _ _ t) ⟨k,y⟩]

end ClockFlow.Shifts
