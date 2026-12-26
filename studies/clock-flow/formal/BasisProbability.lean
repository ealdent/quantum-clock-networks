import ClockFlow.BasisExchange
import ClockFlow.LinearRange

/-! All values are possible on a permitted pair. The interpolation
parameter labels candidate devices, with no interpretation as a duration. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

theorem column_sum (u : U ∈ unitary (Operator I)) (j : I) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one,Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,
    one_apply_eq] using congrArg (fun W : Operator I => W j j) (before u)

theorem exchange_probability (d : distinguishes D) (n : i≠j) (p : ℝ) :
    (∃ U, allowed (charges e) U ∧ selectable D (channel U) ∧ Complex.normSq (U i j)=p) ↔
      p=0 ∨ permitted D e i j ∧ p ∈ Set.Icc (0:ℝ) 1 := by
  letI : Nonempty I := ⟨i⟩
  constructor
  · rintro ⟨U,a,b,rfl⟩
    by_cases h : U i j=0
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨necessary (option_iff.mp ⟨a,b⟩).2 h,Complex.normSq_nonneg _,?_⟩
    rw [← column_sum a.1 j]
    exact Finset.single_le_sum (f:=fun k => Complex.normSq (U k j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have t := always_idle D (charges e)
  rintro (rfl|⟨w,l,r⟩)
  · exact ⟨_,t.1,t.2,by simp [one_apply_ne n]⟩
  apply range_test t (swap_allowed d w)
    (r:=fun U => Complex.normSq (U i j))
    (Complex.continuous_normSq.comp (continuous_id.matrix_elem i j))
  · simpa only [one_apply_ne n,map_zero] using l
  simpa [swap] using r

theorem change_diagonal [Nonempty I] (d : distinguishes D) :
    moves D (charges e) (diagonal x) ↔
      ∃ i j, permitted D e i j ∧ x i≠x j := by
  rw [move_test]
  constructor
  · rintro ⟨X,t,h⟩
    by_contra! b
    exact h (diagonal_test.mpr fun _ _ n => b _ _ (necessary t n)).symm
  rintro ⟨i,j,w,n⟩
  refine ⟨_,(option_iff.mp (swap_allowed d w)).2,fun m => n ?_⟩
  exact diagonal_test.mp m.symm i j (by simp [swap])

end ClockFlow.Conserving
