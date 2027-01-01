import ClockFlow.BasisDerange

/-! A correlated tag reading j can be compared with the label seen
on the other register. The extremes are attained simultaneously for every input. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

open Finset
open scoped Classical

def different (x : I → ℝ) (U : Operator I) :=
  ∑ j, x j*(1-Complex.normSq (U j j))

def mobileMass (D : K → Operator I) (e : L → I → ℂ) (x : I → ℝ) :=
  ∑ j, if mobile D e j then x j else 0

omit [DecidableEq I] in
theorem different_continuous (x : I → ℝ) : Continuous (different x) :=
  continuous_finset_sum _ fun j _ => continuous_const.mul
    (continuous_const.sub (Complex.continuous_normSq.comp (continuous_id.matrix_elem j j)))

theorem frozen (u : U ∈ unitary (Operator I)) (a : U ∈ options D (charges e))
    (h : ¬mobile D e j) : Complex.normSq (U j j)=1 := by
  have c := column_sum u j
  rw [sum_eq_single j] at c
  · exact c
  · intro i _ n
    have t : U i j=0 := by
      by_contra p
      exact h ⟨_,n.symm,(necessary a p).symm⟩
    rw [t,map_zero]
  simp

theorem different_bound {p : I → ℝ} (w : ∀ j, 0≤p j)
    (u : U ∈ unitary (Operator I)) (a : U ∈ options D (charges e)) :
    different p U ∈ Set.Icc 0 (mobileMass D e p) := by
  constructor
  · refine sum_nonneg fun i _ => mul_nonneg (w i) (sub_nonneg.mpr ?_)
    rw [← column_sum u i]
    exact single_le_sum (f:=fun k => Complex.normSq (U k i))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  apply sum_le_sum
  intro i _
  by_cases h : mobile D e i
  · rw [if_pos h]
    exact mul_le_of_le_one_right (w _) (sub_le_self _ (Complex.normSq_nonneg _))
  rw [if_neg h,frozen u a h,sub_self,mul_zero]

theorem mismatch_range [Nonempty I] (d : distinguishes D)
    {p : I → ℝ} (w : ∀ j, 0≤p j) (y : ℝ) :
    (∃ U, allowed (charges e) U ∧ selectable D (channel U) ∧ different p U=y) ↔
    y ∈ Set.Icc 0 (mobileMass D e p) := by
  constructor
  · rintro ⟨U,a,b,rfl⟩
    exact different_bound w a.1 (option_iff.mp ⟨a,b⟩).2
  intro r
  obtain ⟨f,h,n⟩ := derange D e
  apply range_test (always_idle _ _) (perm_device d h) (different_continuous p)
  · simpa [different] using r.1
  apply r.2.trans
  apply sum_le_sum
  intro i _
  by_cases m : mobile D e i
  · simp [m,Cells.perm,n i m]
  have z : f i=i := by by_contra g; exact m ⟨_,Ne.symm g,h i⟩
  simp [m,Cells.perm,z]

end ClockFlow.Conserving
