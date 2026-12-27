import ClockFlow.RecallSharp

/-! A test given a binary branch can use a different effect on each
alternative. Both the reader and the validation contribute Hermitian
contractions. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

def result (W : Bool → Operator I) (X : Operator I) :=
  dot (W true) X-dot (W false) X

def contrast (T : Bool → Operator I) := T true-T false
def bounded (A : Operator I) := 0 ≤ 1-A ∧ 0 ≤ 1+A

theorem bounded_herm (b : bounded X) : X.IsHermitian := by
  have h := (nonneg_iff_posSemidef.mp b.2).isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one] at h
  exact add_left_cancel h

theorem bounded_square (b : bounded X) : X*X ≤ 1 := by
  have n : Commute (1-X) (1+X) :=
    (Commute.one_right _).add_right ((Commute.one_left _).sub_left (Commute.refl _))
  have z := n.mul_nonneg b.1 b.2
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,sub_add_sub_cancel] at z
  exact sub_nonneg.mp z

theorem sign_bound_check (t : ∀ i, effect (T₀ i)) : bounded (contrast T₀) := by
  unfold contrast bounded
  constructor
  · rw [show (1:Operator I)-(T₀ true-T₀ false)=1-T₀ true+T₀ false by abel]
    exact add_nonneg (sub_nonneg.mpr (t true).2) (t false).1
  rw [show (1:Operator I)+(T₀ true-T₀ false)=T₀ true+(1-T₀ false) by abel]
  exact add_nonneg (t true).1 (sub_nonneg.mpr (t false).2)

omit [DecidableEq I] in
theorem binary_add (s : source J R) : J true+J false=R := by
  have a := s.add
  rwa [Fintype.sum_bool] at a

omit [DecidableEq I] in
theorem prob_diff (s : source J R) (k : source K₀ R) (T : Bool → Operator I) :
    2*(score J T-score K₀ T)=result J (contrast T)-result K₀ (contrast T) := by
  have h (X : Operator I) : dot (J true) X + dot (J false) X =
      dot (K₀ true) X + dot (K₀ false) X := by
    rw [← Fintype.sum_bool (f:=fun i => dot (J i) X),← Fintype.sum_bool
      (f:=fun i => dot (K₀ i) X),dot_sum,dot_sum,s.add,k.add]
  have g (S : Operator I) : dot S (contrast T)=dot S (T true)-dot S (T false) := by
    rw [dot_symm,contrast,dot_sub,dot_symm,dot_symm (T false)]
  simp only [score,Fintype.sum_bool,result,g]
  linarith [h (T true),h (T false)]

end ClockFlow.Recall
