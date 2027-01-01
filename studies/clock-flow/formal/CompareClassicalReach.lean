import ClockFlow.CompareClassical

/-! Exact commuting optimum. The same two-dimensional space works
above and below total error one. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

def always (i : Bool) : Qubit := if i then 1 else 0

theorem always_parent : parent always := by
  refine ⟨?_,by rw [Fintype.sum_bool]; simp [always]⟩
  intro i
  cases i
  · exact le_rfl
  exact zero_le_one

theorem always_error (W : Bool → Qubit) : error W always=1-mass (W true) := by
  rw [error,score,Fintype.sum_bool]
  simp [always,dot,mass]

theorem accepts_effect (i : Bool) : effect (accepts i) := by
  cases i
  · exact ⟨north_proj.nonneg,north_proj.le_one⟩
  exact ⟨red_proj.nonneg,red_proj.le_one⟩

theorem classical_below (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) (v : e+f≤1) :
    ∃ (W K G : Bool → Qubit) (R : Qubit), source W R ∧ source K R ∧
      parent G ∧ error W G=e ∧ error K G=f ∧ (∀ i, Commute (G i) (accepts i)) ∧
      score W accepts-score K accepts=e+f := by
  refine ⟨_,_,_,_,first_ok h,second_ok h.1 k.1 v,always_parent,?_,?_,?_,?_⟩
  · rw [always_error,first,if_pos rfl,color_mass]
    ring
  · rw [always_error,second,if_pos rfl,color_mass]
    ring
  · intro i
    cases i
    · exact Commute.zero_left _
    exact Commute.one_left _
  simp only [score,Fintype.sum_bool,accepts,first,second,Bool.false_eq_true,
    if_true,if_false,color_red,color_north]
  ring

theorem classical_reaches (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    ∃ (W K G T : Bool → Qubit) (R : Qubit), source W R ∧ source K R ∧
      parent G ∧ error W G=e ∧ error K G=f ∧ (∀ i, effect (T i)) ∧
      (∀ i, Commute (G i) (T i)) ∧ score W T-score K T=min (e+f) (2-(e+f)) := by
  rcases le_total (e+f) 1 with v|v
  · obtain ⟨W,K,G,R,s,b,g,u,t,c,q⟩ := classical_below h k v
    exact ⟨W,K,G,accepts,R,s,b,g,u,t,accepts_effect,c,by rw [q,min_eq_left (by linarith)]⟩
  obtain ⟨W,K,G,R,s,b,g,u,t,c,q⟩ := classical_below
    (show 1-e ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩)
    (show 1-f ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr k.2,sub_le_self _ k.1⟩) (by linarith)
  refine ⟨W,K,reversed G,accepts,R,s,b,parent_reversed g,?_,?_,accepts_effect,
    fun i => (Commute.one_left _).sub_left (c i),?_⟩
  · rw [reverse_error s,u,sub_sub_cancel]
  · rw [reverse_error b,t,sub_sub_cancel]
  rw [q,min_eq_right (by linarith)]
  ring

end ClockFlow.Recall
