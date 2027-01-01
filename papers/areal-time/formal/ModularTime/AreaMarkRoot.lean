import ModularTime.AreaMarkSquares

/-! Entrywise version of the square-root inequality for positive
matrices. The entries may have arbitrary diagonal weights. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

theorem square_comparison (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ((A-B)*(A-B)).trace.re ≤ ∑ i, ∑ j, ‖(A*A-B*B) i j‖ := by
  obtain ⟨U,hu,hd⟩ := diagonal_basis (ha.isHermitian.sub hb.isHermitian)
  have he (i j : I) (hij : i ≠ j) : (Uᴴ*A*U) i j = (Uᴴ*B*U) i j := by
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,sub_eq_zero]
      using hd i j hij
  have h := square_trace (ha.conjTranspose_mul_mul_same U)
    (hb.conjTranspose_mul_mul_same U) he
  have h1 (M N : Matrix I I ℂ) : Uᴴ*M*U-Uᴴ*N*U = Uᴴ*(M-N)*U := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
  simp only [h1,rotate_product hu,rotate_trace hu] at h
  exact h.trans (diagonal_bound _ hu)

omit [DecidableEq I] in
theorem trace_entries (h : A.IsHermitian) :
    (A*A).trace.re = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have hh : star (A i j) = A j i := congrFun (congrFun h.eq j) i
  rw [← hh,square_entry]

theorem root_positive (A : Matrix I I ℂ) : (CFC.sqrt A).PosSemidef :=
  (CFC.sqrt_nonneg A).posSemidef

theorem square_root (ha : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A ha.nonneg

theorem root_comparison (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (∑ i, ∑ j, ‖CFC.sqrt A i j - CFC.sqrt B i j‖^2) ≤
      ∑ i, ∑ j, ‖A i j - B i j‖ := by
  have h := square_comparison (root_positive A) (root_positive B)
  rw [trace_entries ((root_positive A).isHermitian.sub (root_positive B).isHermitian),
    square_root ha,square_root hb] at h
  exact h

theorem equal_gram (ha : A.PosSemidef) :
    (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  rw [(root_positive A).isHermitian.eq,square_root ha]

theorem column_sum (ha : A.PosSemidef) (i : I) :
    (∑ j, ‖CFC.sqrt A j i‖^2) = (A i i).re := by
  have h := congrArg Complex.re (congrFun (congrFun (equal_gram ha) i) i)
  rw [Matrix.mul_apply,Complex.re_sum] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro j _
  rw [conjTranspose_apply,mul_comm,square_entry]

end ModularTime.Gowdy.HistoryReader.Marks
