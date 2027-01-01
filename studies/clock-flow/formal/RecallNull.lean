import ClockFlow.RecallSingle

/-! For two positive matrices a vanishing trace pairing forces
orthogonal supports, including when either matrix is singular. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

theorem dot_zero (s : 0 ≤ S) (g : 0 ≤ F) (n : dot S F=0) : F*S=0 := by
  have m : weight (CFC.sqrt F*CFC.sqrt S)=0 := by
    rw [← diagonal_pair,move (root_herm F),← Matrix.mul_assoc,root_self g,
      ← evaluate,factor s,n]
  have y := weight_zero.mp m
  calc
    F*S = CFC.sqrt F * (CFC.sqrt F * CFC.sqrt S) * CFC.sqrt S := by
      rw [← Matrix.mul_assoc,root_self g,Matrix.mul_assoc,root_self s]
    _ = 0 := by rw [y]; simp

theorem missed_zero (s : 0 ≤ S) (g : effect F) : missed S F=0 ↔ F*S=S := by
  have h : dot S (1-F)=missed S F := by
    rw [dot_symm,dot_sub,dot_symm,dot_max,dot_symm F,missed]
  constructor
  · intro e
    have k := dot_zero s (sub_nonneg.mpr g.2) (h.trans e)
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at k
  intro e
  rw [missed,dot_symm,dot,e,mass,sub_self]

theorem perfect (s : source W R) (g : parent G) :
    error W G=0 ↔ ∀ i, G i*W i=W i := by
  rw [← s.missing,sum_eq_zero_iff_of_nonneg (fun i _ =>
    (loss_limits (s.pos i) (member g i)).1)]
  simp only [mem_univ,forall_const,fun i => missed_zero (s.pos i) (member g i)]

theorem different (g : parent G) {i j : L} (h : i≠j) : G i ≤ 1-G j := by
  classical
  rw [le_sub_iff_add_le]
  have t : ∑ l ∈ ({i,j}:Finset L), G l=G i+G j := by simp [h]
  rw [← t,← g.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => g.1 k)

end ClockFlow.Recall
