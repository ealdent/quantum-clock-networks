import ClockFlow.ShiftTest
import ClockFlow.RecallNull

/-! The support test needs only diagonal populations. A zero diagonal
entry forces its row to vanish by positivity. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

theorem marked (i : I) : IsStarProjection (single i i 1 : Operator I) := by
  constructor
  · change (single i i 1 : Operator I) * single i i 1=_
    simp
  change (single i i 1 : Operator I)ᴴ=_
  simp

theorem population (r : 0 ≤ R) (i : I) : occupied R i ↔ R i i ≠ 0 := by
  refine ⟨?_,fun k => ⟨i,k⟩⟩
  rintro ⟨j,k⟩ h
  have w : Answer.dot R (single i i 1)=0 := by
    rw [Answer.dot,trace_mul_single]
    simp [h]
  have m := Recall.dot_zero r (marked i).nonneg w
  have q := congrArg (fun T : Operator I => T i j) m
  simp only [single_mul_apply_same,one_mul,zero_apply] at q
  exact k q

theorem no_slot (k : ∀ i, ‖u i‖=1) :
    channel (diagonal u) R=R ↔ ∀ i j, R i j ≠ 0 → u i=u j := by
  rw [fixed (diag_allowed (fun (_ : Unit) (_ : I) => 0) k).1,diagonal_test]

theorem phase_test (k : ∀ i, ‖u i‖=1) (r : 0 ≤ R) (w : R ∈ symmetries (charges e)) :
    normalizedSame (charges e) R (diagonal u) 1 ↔
      ∀ i j, same e i j → R j j≠0 → u i=u j := by
  rw [normalized_criterion (diag_allowed e k) (idle _) r w,
    linear_criterion (diag_allowed e k) (idle _) r w,conjTranspose_one,
    Matrix.one_mul,hidden_diagonal]
  simp only [population r]

theorem router_test (k : ∀ i, ‖u i‖=1) (l : ∀ i, ‖v i‖=1) (r : 0 ≤ R)
    (w : R ∈ symmetries (charges e)) :
    normalizedAny (charges e) R (diagonal u) (diagonal v) ↔
      ∀ i j, same e i j → R j j≠0 → u i=v i := by
  rw [normalized_any_criterion (diag_allowed e k) (diag_allowed e l) r w,
    any_grade (diag_allowed e k) (diag_allowed e l) r w,
    ← slot_equivalence (diag_allowed e l),equal_diagonal]
  simp only [population r]

end ClockFlow.Shifts
