import ClockFlow.PartitionClass

/-! Positivity of all row sums is unusually restrictive here. The
squared lengths already exhaust the total squared length, so all cross
inner products between positive rows must vanish individually. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def row (K : L → Operator I) (R : Operator I) (i : L) := K i*R

omit [DecidableEq L] in
theorem total (k : resolves K) (R : Operator I) : ∑ i, row K R i=R := by
  unfold row
  rw [← Matrix.sum_mul,show ∑ i, K i=1 from k,Matrix.one_mul]

omit [DecidableEq L] in
theorem purity (a : Tag.complete K) (r : R.IsHermitian) (g : positiveRows K R) :
    ∑ i, row K R i * row K R i=R*R := by
  have t (i : L) : row K R i=R*(K i)ᴴ := by
    have h := (nonneg_iff_posSemidef.mp (g i)).isHermitian.eq
    rw [conjTranspose_mul,r.eq] at h
    exact h.symm
  simp_rw [show ∀ i, row K R i*row K R i=R*((K i)ᴴ*K i)*R from by
    intro i
    conv_lhs => lhs; rw [t]
    simp only [row,Matrix.mul_assoc]]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (K i)ᴴ*K i=1 from a,Matrix.mul_one]

omit [DecidableEq I] [DecidableEq L] in
theorem score_total (t : ∑ i, W i=R) (p : ∑ i, W i*W i=R*R) :
    ∑ i, dot (R-W i) (W i)=0 := by
  simp only [dot,Matrix.sub_mul,← Complex.re_sum,← trace_sum,sum_sub_distrib,
    ← Matrix.mul_sum,t,p,sub_self,trace_zero,Complex.zero_re]

omit [DecidableEq I] [DecidableEq L] in
theorem orthogonal (t : ∑ i, W i=R) (g : ∀ i, 0 ≤ W i) (p : ∑ i, W i*W i=R*R)
    (i j : L) (n : i≠j) : W i*W j=0 := by
  classical
  have b (l : L) : 0 ≤ R-W l := sub_nonneg.mpr
    ((single_le_sum (f:=W) (fun z _ => g z) (mem_univ l)).trans_eq t)
  have q := (sum_eq_zero_iff_of_nonneg
    (fun l _ => Recall.positive_dot (b l) (g l))).mp (score_total t p) i (mem_univ _)
  have w : W j ≤ R-W i := by
    rw [← t,← sum_erase_eq_sub (mem_univ i)]
    exact single_le_sum (f:=W) (fun z _ => g z) (mem_erase.mpr ⟨n.symm,mem_univ _⟩)
  apply Recall.dot_zero (g j) (g i)
  rw [dot_symm]
  exact le_antisymm ((Recall.dot_mono (g i) w).trans_eq ((dot_symm _ _).trans q))
    (Recall.positive_dot (g i) (g j))

end ClockFlow.Partition
