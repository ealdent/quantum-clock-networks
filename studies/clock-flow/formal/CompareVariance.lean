import ClockFlow.CompareSigns

/-! A binary branch gives a linear functional dominated by the
second moments in the common state, even for noncommuting tests. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

omit [DecidableEq I] in
theorem add_score (S A B : Operator I) : dot S (A+B)=dot S A+dot S B := by
  simp only [dot,Matrix.mul_add,trace_add,Complex.add_re]

omit [DecidableEq I] in
theorem scale_score (S A : Operator I) (t : ℝ) : dot S (t • A)=t*dot S A := by
  rw [dot_symm,dot_scale,dot_symm]

theorem variance (w : 0 ≤ S) (h : X.IsHermitian) (t : ℝ) :
    0 ≤ dot S (X*X)-2*t*dot S X+t^2*mass S := by
  have p := positive_dot w (posSemidef_conjTranspose_mul_self (X-t • (1:Operator I))).nonneg
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,h.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,smul_sub] at p
  have m (A B : Operator I) : dot S (A-B)=dot S A-dot S B := by
    rw [dot_symm,dot_sub,dot_symm,dot_symm B]
  simp only [m,scale_score,dot_max] at p
  linarith

theorem binary_variance (s : source J R) (h : X.IsHermitian) :
    result J X^2 ≤ dot R (X*X) := by
  let t := result J X
  have v := variance (s.pos true) h t
  have w := variance (s.pos false) h (-t)
  have m := s.mass_eq
  rw [Fintype.sum_bool] at m
  have k : dot R (X*X)=dot (J true) (X*X)+dot (J false) (X*X) := by
    rw [← s.add,← dot_sum,Fintype.sum_bool]
  rw [k]
  unfold t result at *
  nlinarith only [v,w,congrArg (fun r => (dot (J true) X-dot (J false) X)^2*r) m]

theorem correlation (s : source J R) (g : parent G₀) :
    result J (contrast G₀)=1-2*error J G₀ := by
  have m := s.mass_eq
  rw [Fintype.sum_bool] at m
  have k := g.2
  rw [Fintype.sum_bool] at k
  have a (S : Operator I) : dot S (G₀ true)+dot S (G₀ false)=mass S := by
    rw [← add_score,k,dot_max]
  have b (S : Operator I) : dot S (contrast G₀)=dot S (G₀ true)-dot S (G₀ false) := by
    rw [dot_symm,contrast,dot_sub,dot_symm,dot_symm (G₀ false)]
  rw [result,b,b,error,score,Fintype.sum_bool]
  linarith [a (J true),a (J false)]

end ClockFlow.Recall
