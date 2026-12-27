import ClockFlow.PartitionOnce

/-! Coherently summing every block fixes the only possible source.
It has trace one whenever a single sharp account exists, even for a
nonunitary sum. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

omit [DecidableEq I] [DecidableEq L] in
theorem sum_archive (t : ∑ i, K i=U) (R : Operator I) :
    ∑ i, ∑ j, K i*R*(K j)ᴴ=channel U R := by
  simp only [← Matrix.mul_sum,← conjTranspose_sum,← Matrix.sum_mul,t,channel]

omit [DecidableEq L] in
theorem must_use (t : ∑ i, K i=U) (c : Sharp C) (e : archive K R=archive C S) :
    channel U R=S := by
  have h : channel U R=channel 1 S := by
    rw [← sum_archive t,← sum_archive c.full]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => blocks_of_equal e i j
  simpa only [channel,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using h

omit [DecidableEq L] in
theorem Sharp.complete (c : Sharp C) : Tag.complete C := by
  apply Eq.trans _ c.full
  exact sum_congr rfl fun i _ => by
    rw [show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint]
    exact (c.sharp i).isIdempotentElem

omit [DecidableEq L] in
theorem source_density (a : Tag.complete K) (r : GroundRelation.density R)
    (c : Sharp C) (e : archive K R=archive C S) : GroundRelation.density S := by
  refine ⟨nonneg_iff_posSemidef.mp ?_,?_⟩
  · rw [← must_use rfl c e]
    exact channel_pos r.1.nonneg _
  have h := (archive_density a r).2
  rw [e,archive,trace_mul_cycle,Coherence.isometry c.complete,Matrix.one_mul] at h
  exact h

omit [DecidableEq I] [DecidableEq L] in
theorem agrees (t : ∑ i, K i=U) (d : diagonal K R) : unread K R=channel U R := by
  rw [← sum_archive t]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rfl
  · exact fun j _ n => d i j n.symm
  simp

end ClockFlow.Partition
