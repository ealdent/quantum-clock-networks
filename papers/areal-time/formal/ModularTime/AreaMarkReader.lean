import ModularTime.AreaMarkRoot

/-! A square-root reader. Column i of the root represents candidate i
with its actual weight. The correct outcome is coordinate i. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def offMass (A : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ‖A i j‖

def correct (A : Matrix I I ℂ) : ℝ := ∑ i, ‖CFC.sqrt A i i‖^2

def reference (A : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonal (fun i => ↑(Real.sqrt (A i i).re))

theorem reference_positive (A : Matrix I I ℂ) : (reference A).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _,rfl⟩

theorem reference_diag (ha : A.PosSemidef) (i : I) :
    (reference A * reference A) i i = A i i := by
  rw [reference,Matrix.mul_diagonal,diagonal_apply_eq,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (real_diagonal ha i)]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (diagonal_positive ha i)).2

theorem reference_off (A : Matrix I I ℂ) {i j : I} (h : i ≠ j) :
    (reference A * reference A) i j = 0 := by
  rw [reference,Matrix.mul_diagonal,diagonal_apply_ne _ h,zero_mul]

theorem reference_error (ha : A.PosSemidef) :
    (∑ i, ∑ j, ‖(A-reference A * reference A) i j‖) = offMass A := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Matrix.sub_apply]
  split_ifs with h
  · subst j; rw [reference_diag ha,sub_self,norm_zero]
  rw [reference_off _ h,sub_zero]

theorem error_bound (ha : A.PosSemidef) : A.trace.re - correct A ≤ offMass A := by
  have hr := root_positive A
  have ht := trace_entries hr.isHermitian
  rw [square_root ha] at ht
  have hh := square_comparison hr (reference_positive A)
  rw [square_root ha,reference_error ha,
    trace_entries (hr.isHermitian.sub (reference_positive A).isHermitian)] at hh
  apply le_trans _ hh
  rw [ht,correct,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hp : (∑ j : I, if i = j then ‖CFC.sqrt A i j‖^2 else 0) = ‖CFC.sqrt A i i‖^2 := by
    simp
  rw [← hp,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [Matrix.sub_apply]
  split_ifs with h
  · rw [sub_self]
    exact sq_nonneg _
  rw [reference,diagonal_apply_ne _ h,sub_zero,sub_zero]

theorem square_reader (ha : A.PosSemidef) :
    ∃ R : Matrix I I ℂ, Rᴴ*R = A ∧
      (∑ i, ((∑ j, ‖R j i‖^2) - ‖R i i‖^2)) ≤ offMass A := by
  refine ⟨CFC.sqrt A,equal_gram ha,?_⟩
  simp_rw [column_sum ha]
  rw [sum_sub_distrib]
  have h := error_bound ha
  rwa [Matrix.trace,Complex.re_sum] at h

end ModularTime.Gowdy.HistoryReader.Marks
