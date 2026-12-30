import ModularTime.OneOrbit
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace ModularTime.Choice
open Set Real Returns Ruler
open scoped ComplexConjugate
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
  {P : Matrix I I ℂ} {i j : I}

omit [Fintype I] [DecidableEq I] in
theorem offzero (a : sole P i j) {x y : I} (h : x ≠ y)
    (m : ¬(i=x ∧ j=y)) (n : ¬(i=y ∧ j=x)) : P x y = 0 := by
  by_contra u
  exact (a _ _ h u).elim m n

theorem row_pair (a : sole P i j) (p : P*P = P) (m : i ≠ j)
    (x : I) (h : x = i ∨ x = j) (y : I) :
    P x i * P i y + P x j * P j y = P x y := by
  have g : (P*P) x y = P x y := by rw [p]
  rw [Matrix.mul_apply] at g
  have r : (∑ k : I, P x k*P k y) = ∑ k ∈ ({i,j} : Finset I), P x k*P k y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ o
    simp at o
    rw [offzero a (x := x) (y := k) (by grind) (by grind) (by grind),zero_mul]
  simpa [r,m] using g

theorem diagonal (a : sole P i j) (p : P*P = P) (m : i ≠ j)
    (e : P i j ≠ 0) : P i i + P j j = 1 := by
  apply mul_right_cancel₀ e
  rw [one_mul,add_mul,mul_comm (P j j)]
  exact row_pair a p m i (.inl rfl) j

theorem cycle (a : sole P i j) (p : P*P = P) (m : i ≠ j) (e : P i j ≠ 0) (x y : I) :
    P x i * P i j * P j y = P x j * P j i * P i y := by
  have t := diagonal a p m e
  have g : P j i * P i j = P j j * P i i := by
    linear_combination (row_pair a p m j (.inr rfl) j) - (P j j)*t
  have l : P x i * P i j = P x j * P i i := by
    by_cases h : x = i ∨ x = j
    · rcases h with rfl|rfl
      · ring
      exact g
    rw [offzero a (x := x) (y := i) (by grind) (by grind) (by grind),
      offzero a (x := x) (y := j) (by grind) (by grind) (by grind),zero_mul,zero_mul]
  have r : P j i * P i y = P j y * P i i := by
    by_cases h : y = i ∨ y = j
    · rcases h with rfl|rfl
      · rfl
      exact g
    rw [offzero a (x := i) (y := y) (by grind) (by grind) (by grind),
      offzero a (x := j) (y := y) (by grind) (by grind) (by grind),mul_zero,zero_mul]
  rw [l,mul_assoc (P x j) (P j i),r]
  ring
end
end ModularTime.Choice
