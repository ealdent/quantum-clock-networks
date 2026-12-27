import ClockFlow.RecallSplit

/-! Uniform error over every joint decision based on the label and a
quantum test. The resident is held fixed for all candidate decompositions. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

theorem sum_penalty (s : source W R) (g : parent G) :
    ∑ i, penalty (mass (W i)) (missed (W i) (G i)) ≤ penalty 1 (error W G) := by
  have n (i : L) := loss_limits (s.pos i) (member g i)
  have a := Real.sum_sqrt_mul_sqrt_le (f:=fun i => missed (W i) (G i))
    (g:=fun i => 4*mass (W i)-3*missed (W i) (G i)) univ
      (fun i => (n i).1) (fun i => by linarith [(n i).1,(n i).2])
  rw [s.missing,sum_sub_distrib,← mul_sum,← mul_sum,s.mass_eq,s.missing] at a
  unfold penalty
  rw [← sum_div,sum_add_distrib,s.missing]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl a) (by norm_num)

theorem rebuild_mono (s : A ≤ B) (F : Operator I) : rebuild F A ≤ rebuild F B := by
  have k := recovered (sub_nonneg.mpr s) F
  rwa [rebuild,channel,Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at k

theorem upper (s : source W R) (g : parent G) (t : ∀ i, effect (T i)) :
    score W T-score (snapshot G R) T ≤ penalty 1 (error W G) := by
  rw [score,score,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (sum_penalty s g)
  intro i _
  apply le_trans _ (one_side (s.pos i) (member g i) (t i))
  apply sub_le_sub_left
  rw [dot_symm,dot_symm (snapshot G R i)]
  exact dot_mono (t i).1 (rebuild_mono (s.contains i) (G i))

theorem complement (m : ∑ i, mass (W i)=1) (T : L → Operator I) :
    score W (fun i => 1-T i)=1-score W T := by
  have h (i : L) : dot (W i) (1-T i)=mass (W i)-dot (W i) (T i) := by
    rw [dot_symm,dot_sub,dot_symm,dot_max,dot_symm (T i)]
  simp only [score,h,sum_sub_distrib,m]

theorem uniform (s : source W R) (g : parent G) (t : ∀ i, effect (T i)) :
    |score W T-score (snapshot G R) T| ≤ penalty 1 (error W G) := by
  have a := upper s g (T:=fun i => 1-T i)
    (fun i => ⟨sub_nonneg.mpr (t i).2,sub_le_self _ (t i).1⟩)
  rw [complement s.mass_eq,complement (snapshot_mass s g)] at a
  exact abs_le.mpr ⟨by linarith,upper s g t⟩

end ClockFlow.Recall
