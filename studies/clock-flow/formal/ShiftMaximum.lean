import ClockFlow.ShiftColumn

/-! The symmetric question about the most separated available pair
is optimal for a basis input among all repeated sharp questions. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

def gapSet (e : D → I → ℂ) (u : I → ℂ) (j : I) :=
  {x : ℝ | ∃ P ∈ symmetries (charges e), IsStarProjection P ∧ disagree P (diagonal u) (ray j)=x}

theorem gap_upper {P : Operator I} (a : P ∈ symmetries (charges e))
    (p : IsStarProjection P) {x : ℝ} (b : ∀ i, same e i j → Complex.normSq ((u i-u j)/2)≤x) :
    disagree P (diagonal u) (ray j)≤x := by
  rw [average_gap p]
  apply le_trans _ (show _ ≤ x from le_of_eq (show
    ∑ i, x*Complex.normSq (Answer.reflect P i j)=x by
      rw [← mul_sum,column_sum (Answer.mirror p).unit,mul_one]))
  have k : Answer.reflect P ∈ symmetries (charges e) := by
    rw [Answer.reflect,two_smul]
    exact (symmetries _).sub_mem ((symmetries _).add_mem a a) (here_one _)
  apply sum_le_sum
  intro i _
  by_cases y : Answer.reflect P i j=0
  · simp [y]
  exact mul_le_mul_of_nonneg_right (b i (entries.mp k _ _ y)) (Complex.normSq_nonneg _)

theorem largest (e : D → I → ℂ) (u : I → ℂ) (j : I) :
    ∃ i, same e i j ∧ IsGreatest (gapSet e u j) (Complex.normSq ((u i-u j)/2)) := by
  classical
  let E := univ.filter (fun i => same e i j)
  have m : j ∈ E := mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  obtain ⟨i,k,h⟩ := exists_max_image E (fun i => Complex.normSq ((u i-u j)/2)) ⟨j,m⟩
  have t := (mem_filter.mp k).2
  refine ⟨i,t,⟨_,symmetric_here t,symmetric_sharp i j,half_gap u i j⟩,?_⟩
  rintro _ ⟨P,a,p,rfl⟩
  exact gap_upper a p fun b y => h b (mem_filter.mpr ⟨mem_univ _,y⟩)

end ClockFlow.Shifts
