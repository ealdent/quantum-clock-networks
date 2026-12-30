import ModularTime.SingleBlock

namespace ModularTime.Choice
open Set Real Returns Ruler
open scoped ComplexConjugate
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
  {P : Matrix I I ℂ} {i j : I}

theorem middle (a : sole P i j) (p : P*P = P) (m : i ≠ j)
    (e : P i j ≠ 0) (x y k l : I) :
    P x k * P k l * P l y = P x l * P l k * P k y := by
  by_cases t : k = l
  · rw [t]
  by_cases w : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cycle a p m e _ _
    exact (cycle a p m e _ _).symm
  rw [offzero a t (by grind) (by grind),offzero a (Ne.symm t) (by grind) (by grind)]
  simp

def compress (P : Matrix I I ℂ) (x : I → ℂ) := P * (Matrix.diagonal x * P)

theorem product (p : P*P = P) (a b : I → ℂ) (x y : I) :
    (compress P a * compress P b) x y =
      ∑ l, ∑ k, P x k * P k l * P l y * (a k*b l) := by
  have q : compress P a * compress P b =
      (P*Matrix.diagonal a*P)*(Matrix.diagonal b*P) := by
    simp only [compress,Matrix.mul_assoc,← Matrix.mul_assoc P P,p]
  rw [q,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [diagonal_mul,Matrix.mul_apply,Finset.sum_mul]
  simp only [mul_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If a changing projection's complete time family can be
selected from stationary data diagonal in this basis, **all**
jointly diagonal quantities commute after compression to yes. -/
theorem no_internal_change {E : I → ℝ} (s : selectable E P)
    (p : P*P = P) (g : E i ≠ E j) (e : P i j ≠ 0) (a b : I → ℂ) :
    Commute (compress P a) (compress P b) := by
  have m : i ≠ j := fun z => g (congrArg E z)
  change compress P a * compress P b = compress P b * compress P a
  ext x y : 1
  rw [product p,product p,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [middle (restrict s g e) p m e,mul_comm (a k)]
end
end ModularTime.Choice
