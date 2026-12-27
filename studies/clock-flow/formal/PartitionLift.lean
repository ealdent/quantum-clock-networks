import ClockFlow.PartitionConditional

/-! A question settled with certainty on a conditional density is
also settled on the corresponding occupied amplitude. Thus a perfect
reader of the label fixes the off-diagonal blocks as well. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

theorem lift_zero (r : 0 ≤ R) (z : A*channel B R=0) : A*B*R=0 := by
  have t := Repeat.root_gram r
  have e : channel B R=(B*CFC.sqrt R)*(B*CFC.sqrt R)ᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B _ (CFC.sqrt R)ᴴ,t,channel]
  rw [e,← Repeat.gram_kernel,← Matrix.mul_assoc] at z
  rw [← t,← Matrix.mul_assoc,z,Matrix.zero_mul]

theorem lift_one (r : 0 ≤ R) (z : A*channel B R=channel B R) : A*B*R=B*R := by
  have h := lift_zero (A:=1-A) r (by rw [Matrix.sub_mul,Matrix.one_mul,z,sub_self] :
    (1-A)*channel B R=0)
  rwa [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,sub_eq_zero,eq_comm] at h

omit [DecidableEq L] in
theorem selected (a : Tag.complete K) (r : GroundRelation.density R)
    (c : Sharp C) (e : ∀ i, C i*unread K R=branch K R i) :
    Recall.error (branch K R) C=0 := by
  apply (Recall.perfect (source_of a r) c.parent).mpr
  intro i
  rw [← e,← Matrix.mul_assoc,show C i*C i=C i from (c.sharp i).isIdempotentElem]

omit [DecidableEq L] in
theorem align_reader (a : Tag.complete K) (r : GroundRelation.density R)
    (t : ∑ i, K i=U) (c : Sharp C) (e : Recall.error (branch K R) C=0)
    (i : L) : C i*U*R=K i*R := by
  classical
  have b := source_of a r
  rw [← t,Matrix.mul_sum,Matrix.sum_mul,sum_eq_single i]
  · exact lift_one r.1.nonneg ((Recall.perfect b c.parent).mp e i)
  · exact fun j _ n => lift_zero r.1.nonneg (Recall.exact_block b c.parent e i j n.symm)
  simp

omit [DecidableEq L] in
theorem full_reader (a : Tag.complete K) (r : GroundRelation.density R)
    (t : ∑ i, K i=U) (c : Sharp C) (e : Recall.error (branch K R) C=0) :
    archive K R=archive C (channel U R) := by
  have h := align_reader a r t c e
  ext ⟨i,l⟩ ⟨j,b⟩ : 1
  rw [archive_block,archive_block,Twin.equal_block r.1.isHermitian (h l).symm (h b).symm]

end ClockFlow.Partition
