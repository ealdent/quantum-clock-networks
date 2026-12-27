import ClockFlow.PartitionBlocks

/-! One conserving binary question separates a failure of the row
criterion from every diagonal record state. It can be asked of a single
stationary archive, given joint access to the labels and the system. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def probe (K : L → Operator I) (R : Operator I) := inspect (archive K R) (muted K R)

theorem probe_stays (x : A.IsHermitian) (c : Commute A R) (k : ∀ i, Commute A (K i)) :
    Commute (blockDiagonal (fun _ : L => A)) (probe K R) :=
  inspect_stays (Coherence.archive_commutes x k c) (mute_charge x c k)

theorem probe_fair (K : L → Operator I) (R : Operator I)
    (w : GroundRelation.density (blockDiagonal W)) :
    dot (blockDiagonal W) (probe K R)=1/2 := by
  rw [probe,inspect_score w,no_cross,sub_self,zero_div,add_zero]

theorem exact_gain (a : Tag.complete K) (r : GroundRelation.density R) :
    Recall.effect (probe K R) ∧ dot (archive K R) (probe K R)=
      1/2+Tag.weight (archive K R-muted K R)/2 :=
  ⟨legal_test (archive_density a r) (mute_ok a r),
    inspect_gain (archive_density a r) (mute_ok a r) (no_cross _ _ _)⟩

theorem detects [Nonempty L] (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I))
    (a : Tag.complete K) (r : GroundRelation.density R) :
    1/2 < dot (archive K R) (probe K R) ↔ ¬staticFit K R := by
  rw [(exact_gain a r).2,lt_add_iff_pos_right,
    div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),Tag.weight_positive,
    ne_eq,sub_eq_zero,mute_iff,absence t u a r.1.nonneg]

theorem any_static (K : L → Operator I) (R : Operator I) (c : Sharp C)
    (x : quiet C S) (s : GroundRelation.density (archive C S)) :
    dot (archive C S) (probe K R)=1/2 := by
  have h := mute_iff.mpr (sharp_diagonal c x)
  rw [h] at s ⊢
  exact probe_fair _ _ s

end ClockFlow.Partition
