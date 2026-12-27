import ClockFlow.RecallSingle

/-! A test compatible with the reader cannot exploit coherence across
its alternatives. The bound then reduces to the misreading probability. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

theorem simple (s : 0 ≤ S) (g : effect F) (a : effect A) (c : Commute F A) :
    dot S A-dot (rebuild F S) A ≤ missed S F := by
  have k := sqrt_commutes (nonneg_iff_posSemidef.mp g.1) c
  have t : dot (rebuild F S) A=dot S (F*A) := by
    rw [transfer,rebuild,channel,(root_herm _).eq,Matrix.mul_assoc,← k.eq,
      ← Matrix.mul_assoc,root_self g.1]
  have r := ((Commute.one_left (1-A)).sub_left ((Commute.one_right F).sub_right c)).mul_nonneg
    (sub_nonneg.mpr g.2) (sub_nonneg.mpr a.2)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,sub_nonneg] at r
  have n := dot_mono s r
  rw [dot_symm S (A-_),dot_sub,dot_symm A,dot_symm (F*A),
    dot_symm S (1-F),dot_sub,dot_symm 1 S,dot_max,dot_symm F] at n
  rw [t]
  exact n

theorem local_upper (s : source W R) (g : parent G) (t : ∀ i, effect (T i))
    (c : ∀ i, Commute (G i) (T i)) :
    score W T-score (snapshot G R) T ≤ error W G := by
  rw [score,score,← sum_sub_distrib,← s.missing]
  apply sum_le_sum
  intro i _
  apply le_trans _ (simple (s.pos i) (member g i) (t i) (c i))
  apply sub_le_sub_left
  rw [dot_symm,dot_symm (snapshot G R i)]
  exact dot_mono (t i).1 (rebuild_mono (s.contains i) (G i))

theorem compatible (s : source W R) (g : parent G) (t : ∀ i, effect (T i))
    (c : ∀ i, Commute (G i) (T i)) :
    |score W T-score (snapshot G R) T| ≤ error W G := by
  have a := local_upper s g (T:=fun i => 1-T i)
    (fun i => ⟨sub_nonneg.mpr (t i).2,sub_le_self _ (t i).1⟩)
    (fun i => (Commute.one_right _).sub_right (c i))
  rw [complement s.mass_eq,complement (snapshot_mass s g)] at a
  exact abs_le.mpr ⟨by linarith,local_upper s g t c⟩

end ClockFlow.Recall
