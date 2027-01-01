import ModularTime.AreaMarkReader

/-! Pointwise control for a prescribed mark of unit norm. The root
column stays close to the corresponding coordinate vector. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [DecidableEq I] {A R : Matrix I I ℂ}

omit [DecidableEq I] in
theorem norm_column (A : Matrix I I ℂ) (i : I) :
    ((Aᴴ*A) i i).re = ∑ j, ‖A j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,mul_comm,square_entry]

theorem root_expansion (hr : R.PosSemidef) (ha : R*R = A) :
    (A-1)ᴴ*(A-1) - (R-1)ᴴ*(R-1) = (R-1)ᴴ*(A+R+R)*(R-1) := by
  have he : A-1 = (R+1)*(R-1) := by
    rw [Matrix.add_mul,Matrix.mul_sub,one_mul,mul_one,ha]
    abel
  have hf : (R+1)ᴴ*(R+1)-1 = A+R+R := by
    rw [conjTranspose_add,hr.isHermitian.eq,conjTranspose_one,Matrix.add_mul,one_mul,
      Matrix.mul_add,mul_one,ha]
    abel
  rw [he,conjTranspose_mul,← hf]
  conv_rhs =>
    lhs
    rw [Matrix.mul_sub,mul_one]
  conv_rhs => rw [Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem column_close (ha : A.PosSemidef) (i : I) :
    (∑ j, ‖(CFC.sqrt A-1) j i‖^2) ≤ ∑ j, ‖(A-1) j i‖^2 := by
  have hr := root_positive A
  have hp := ((ha.add hr).add hr).conjTranspose_mul_mul_same (CFC.sqrt A-1)
  rw [← root_expansion hr (square_root ha)] at hp
  have h := real_diagonal hp i
  rw [Matrix.sub_apply,Complex.sub_re,norm_column,norm_column] at h
  exact sub_nonneg.mp h

theorem column_error (ha : A.PosSemidef) {i : I} (hi : A i i = 1) :
    1 - ‖CFC.sqrt A i i‖^2 ≤ ∑ j, ‖(A-1) j i‖^2 := by
  apply le_trans _ (column_close ha i)
  have h := column_sum ha i
  rw [hi,Complex.one_re] at h
  rw [← h]
  have he : (∑ j : I, if j = i then ‖CFC.sqrt A j i‖^2 else 0) = ‖CFC.sqrt A i i‖^2 :=
    by simp
  rw [← he,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  split_ifs with hj
  · rw [sub_self]; exact sq_nonneg _
  rw [Matrix.sub_apply,Matrix.one_apply_ne hj,sub_zero,sub_zero]

end ModularTime.Gowdy.HistoryReader.Marks
