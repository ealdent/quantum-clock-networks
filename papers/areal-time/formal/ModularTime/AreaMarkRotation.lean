import Mathlib.Analysis.Matrix.Order

/-! Changing orthonormal basis can never make the sum of absolute
diagonal entries exceed the sum over all original entries. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1350000

variable {I : Type*} [Fintype I] [DecidableEq I] {A U : Matrix I I ℂ}

theorem diagonal_positive (h : A.PosSemidef) (i : I) : 0 ≤ A i i := by
  simpa [dotProduct,Pi.single_apply] using h.2 (Pi.single i 1)

theorem real_diagonal (h : A.PosSemidef) (i : I) : 0 ≤ (A i i).re :=
  (Complex.le_def.mp (diagonal_positive h i)).1

theorem square_entry (z : ℂ) : (z * star z).re = ‖z‖^2 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem row_mass (hu : U*Uᴴ = 1) (i : I) : ∑ k, ‖U i k‖^2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hu i) i)
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,square_entry,
    Matrix.one_apply_eq,Complex.one_re] using h

theorem row_cross (hu : U*Uᴴ = 1) (i j : I) : ∑ k, ‖U i k‖*‖U j k‖ ≤ 1 := by
  have h : (∑ k, ‖U i k‖*‖U j k‖) ≤ ∑ k, (‖U i k‖^2+‖U j k‖^2)/2 := by
    apply sum_le_sum
    intro k _
    nlinarith only [sq_nonneg (‖U i k‖-‖U j k‖)]
  rw [← sum_div,sum_add_distrib,row_mass hu,row_mass hu] at h
  linarith only [h]

theorem diagonal_bound (A : Matrix I I ℂ) (hu : U*Uᴴ = 1) :
    (∑ k, ‖(Uᴴ*A*U) k k‖) ≤ ∑ i, ∑ j, ‖A i j‖ := by
  have h (k : I) : ‖(Uᴴ*A*U) k k‖ ≤
      ∑ i, ∑ j, ‖U i k‖*‖U j k‖*‖A i j‖ := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine le_of_eq (sum_congr rfl ?_)
    intro j _
    rw [conjTranspose_apply,norm_mul,norm_mul,norm_star]
    ring
  apply (sum_le_sum (s := Finset.univ) (fun k _ => h k)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (row_cross hu i j)

end ModularTime.Gowdy.HistoryReader.Marks
