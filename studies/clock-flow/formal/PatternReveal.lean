import ClockFlow.PatternMarginal

/-! If a group omits a required setting, flip just that bit and ask
whether all visible records are zero. Every surviving change has one sign. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ} {R : Finset (Rule J)}

omit [Fintype J] in
theorem char_seen (b : A ⊆ B) (e : hide false B y=blank J) :
    character A y=1 := by
  apply prod_eq_one
  intro j h
  have t := congrFun e j
  simp only [hide,if_pos (b h),blank] at t
  rw [t,value_blank]

theorem positive_contrast {r : Rule J} (h : r.1 ⊆ B) :
    0 < contrast B (blank J) r := by
  unfold contrast group
  apply sum_pos'
  · intro y _
    split
    · rename_i e
      rw [char_seen h e]
      norm_num
    exact le_rfl
  refine ⟨blank J,mem_univ _,?_⟩
  have m : hide false B (blank J)=blank J := by funext j; simp [hide,blank]
  rw [if_pos m,char_blank]
  norm_num

theorem nonnegative_contrast (B : Finset J) (r : Rule J) :
    0 ≤ contrast B (blank J) r := by
  by_cases h : r.1 ⊆ B
  · exact (positive_contrast h).le
  rw [contrast,char_hidden h]

theorem reveal {r : Rule J} (k : r ∈ R) (t : r.1 ⊆ A) :
    group (hide false A) (signal R (Cube.flip r.2 (blank J))) (blank J) <
      group (hide false A) (signal R (blank J)) (blank J) := by
  rw [project_signal,project_signal]
  apply sum_lt_sum
  · intro q _
    rw [show value (blank J q.2)=1 from rfl]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans_eq (value_norm _)) (nonnegative_contrast A q)
  refine ⟨r,k,?_⟩
  apply mul_lt_mul_of_pos_right _ (positive_contrast (r:=r) t)
  simp [Cube.flip,blank,value_mark,value_blank]

theorem law_exact (h : 0<a) (A : Finset J) :
    autonomous false false (law R a) A ↔ satisfies R A := by
  refine ⟨fun m => ?_,fun k => law_allowed k _⟩
  intro r k t
  by_contra n
  have b := masked_flip n (blank J)
  have g := (m (Cube.flip r.2 (blank J))).trans
    ((congrArg (fun z => group (hide false A) (law R a z)) b).trans (m (blank J)).symm)
  have e := congrFun g (blank J)
  rw [project_law,project_law] at e
  exact (ne_of_lt (div_lt_div_of_pos_right
    (add_lt_add_left (mul_lt_mul_of_pos_left (reveal k t) h) _) (size_pos J))) e

end ClockFlow.Schedule
