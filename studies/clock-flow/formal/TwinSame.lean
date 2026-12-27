import ClockFlow.TwinBlocks

/-! Certainty of disagreement makes a static complementary answer
and an actual insertion yield exactly the same final density. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def staticPair (P R : Operator I) := archive (once P) R

theorem static_display (p : IsStarProjection P) (c : Commute P R) :
    staticPair P R=display P (common P R) := by
  rw [staticPair,← two_as_one p]
  exact report_display p.one_sub ((Commute.one_left _).sub_left c) P 1

theorem complete_once (p : IsStarProjection P) : Tag.complete (once P) := by
  rw [Tag.complete,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp only [once,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,
    Matrix.mul_zero,zero_add,add_zero]
  simpa only [Tag.complete,Fintype.sum_bool,add_comm] using bit_complete p

theorem equal_full (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R)
    (z : channel U R=R) (t : disagree P U R=1) :
    report P P U R=staticPair P R := by
  have k := choice_parent p.one_sub
  have m : selected P U R=common P R :=
    Recall.unique (selected_valid r p c z) (common_valid r p c) k
      (by rw [chosen_error,t,sub_self]) (common_perfect r p c)
  rw [report_display p c,static_display p c,m]

theorem setting (a : P ∈ symmetries H) (b : Bool × Bool) : once P b ∈ symmetries H := by
  unfold once
  split
  · exact (symmetries H).zero_mem
  exact bit_here a _

theorem static_density (r : GroundRelation.density R) (p : IsStarProjection P) :
    GroundRelation.density (staticPair P R) := archive_density (complete_once p) r

theorem static_preserved (h : ∀ i, (H i).IsHermitian) (r : R ∈ symmetries H)
    (a : P ∈ symmetries H) (i : D) :
    Commute (blockDiagonal (fun _ : Bool × Bool => H i)) (staticPair P R) :=
  archive_preserves h (fun j (_ : Bool × Bool) => h j)
    (fun j v => (central_iff.mp (setting a v) _ ⟨j,Or.inl rfl⟩).symm.eq) i
    (central_iff.mp r _ ⟨i,Or.inl rfl⟩).symm

end ClockFlow.Twin
