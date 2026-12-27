import ClockFlow.RecallExample

/-! Both constants are optimal at every error level. One two-level
state and the same reader suffice for both comparisons. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

theorem direction (a b : ℝ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ a*x+b*y=Real.sqrt (a^2+b^2) := by
  let r := Real.sqrt (a^2+b^2)
  have h : r^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases z : r=0
  · have m : a=0 := by nlinarith [sq_nonneg b]
    exact ⟨1,0,by norm_num,by change _=r; simp [m,z]⟩
  refine ⟨a/r,b/r,?_,?_⟩
  · field_simp
    nlinarith
  change _=r
  field_simp
  nlinarith

theorem prepare (h : e ∈ Set.Icc (0:ℝ) 1) :
    ∃ b : ℝ, 0 ≤ b ∧ (1-2*e)^2+b^2=1 ∧ b^2=4*e*(1-e) := by
  have n := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.1)
    (sub_nonneg.mpr h.2))
  exact ⟨_,Real.sqrt_nonneg _,by nlinarith,n⟩

theorem reaches (h : e ∈ Set.Icc (0:ℝ) 1) :
    ∃ (W G T K : Bool → Qubit) (R : Qubit),
      source W R ∧ parent G ∧ error W G=e ∧
      (∀ i, effect (T i)) ∧ score W T-score (snapshot G R) T=penalty 1 e ∧
      (∀ i, effect (K i)) ∧ (∀ i, Commute (G i) (K i)) ∧
      score W K-score (snapshot G R) K=e := by
  obtain ⟨b,_,p,y⟩ := prepare h
  obtain ⟨u,v,q,j⟩ := direction (-e) b
  have t := spin_proj q
  refine ⟨_,_,probe (spin u v),probe 1,_,memory_valid p,parent_polar north_proj,
    memory_error _ _,check_probe ⟨t.nonneg,t.le_one⟩,?_,check_probe ⟨zero_le_one,le_rfl⟩,?_,?_⟩
  · rw [trial,penalty,← Real.sqrt_mul h.1,north,spin_dot,spin_dot,
      show e*(4*1-3*e)=(-e)^2+b^2 by nlinarith,← j]
    ring
  · intro i
    cases i
    · exact Commute.zero_right _
    exact Commute.one_right _
  rw [trial,dot_max,dot_max,north,spin_mass,spin_mass]
  ring

end ClockFlow.Recall
