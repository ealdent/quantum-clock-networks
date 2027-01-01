import ModularTime.AreaMarkTangent

/-! Pointwise error of a subnormalized signal. The same square-root
measurement works simultaneously in every column. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1300000

theorem half_sum {d b c : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (h : d^3 ≤ (d^2+b^2)*c^2) : 2*(d-c^2) ≤ b := by
  rcases hd.eq_or_lt with h0|h0
  · nlinarith only [h0,hb,sq_nonneg c]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d^2+b^2)
  nlinarith only [h,mul_nonneg hb (sq_nonneg (d-b))]

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def outside (A : Matrix I I ℂ) (i : I) : ℝ :=
  ∑ j ∈ univ.erase i, ‖A j i‖

theorem column_square (ha : A.PosSemidef) (i : I) :
    (∑ j, ‖A j i‖^2) ≤ (A i i).re^2+(outside A i)^2 := by
  rw [← add_sum_erase _ _ (mem_univ i),norm_diag ha,outside]
  exact add_le_add le_rfl (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))

theorem error_column (ha : A.PosSemidef) (i : I) :
    2*((A i i).re-‖CFC.sqrt A i i‖^2) ≤ outside A i := by
  exact half_sum (real_diagonal ha i) (sum_nonneg fun _ _ => norm_nonneg _)
    ((montanaro ha i).trans (mul_le_mul_of_nonneg_right (column_square ha i) (sq_nonneg _)))

theorem point_reader (ha : A.PosSemidef) :
    ∃ R : Matrix I I ℂ, Rᴴ*R = A ∧
      ∀ i, 2*((∑ j, ‖R j i‖^2) - ‖R i i‖^2) ≤ outside A i := by
  refine ⟨CFC.sqrt A,equal_gram ha,fun i => ?_⟩
  rw [column_sum ha]
  exact error_column ha i

theorem label_reader {T : Type*} [Fintype T] {F : T → Matrix I I ℂ}
    (hf : ∀ l, (F l).PosSemidef) :
    ∃ R : T → Matrix I I ℂ, (∀ l, (R l)ᴴ*(R l) = F l) ∧
      ∀ i, 2*(∑ l, ((∑ j, ‖R l j i‖^2) - ‖R l i i‖^2)) ≤
        ∑ j ∈ univ.erase i, ∑ l, ‖F l j i‖ := by
  choose R hr he using fun l => point_reader (hf l)
  refine ⟨R,hr,fun i => ?_⟩
  rw [mul_sum,sum_comm (s:=univ.erase i)]
  exact sum_le_sum (fun l _ => he l i)

end ModularTime.Gowdy.HistoryReader.Marks
