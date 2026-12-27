import ClockFlow.PartitionEffect

/-! Remove only the blocks between different labels. Every block
diagonal observer statistic is preserved. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def muted (K : L → Operator I) (R : Operator I) :=
  blockDiagonal (fun i => channel (K i) R)

omit [DecidableEq I] [Fintype L] in
theorem mute_iff : archive K R=muted K R ↔ diagonal K R := by
  constructor
  · intro e l b n
    ext i j : 1
    rw [← archive_block,e]
    simp [muted,blockDiagonal_apply,n]
  intro d
  ext ⟨i,l⟩ ⟨j,b⟩ : 1
  rw [archive_block]
  by_cases h : l=b
  · subst b
    simp [muted,blockDiagonal_apply,channel]
  rw [d l b h]
  simp [muted,blockDiagonal_apply,h]

omit [DecidableEq I] in
theorem mute_trace (K : L → Operator I) (R : Operator I) :
    trace (muted K R)=trace (archive K R) := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,archive_block]
  simp only [muted,blockDiagonal_apply,if_true,channel]

theorem mute_ok (a : Tag.complete K) (r : GroundRelation.density R) :
    GroundRelation.density (muted K R) :=
  ⟨nonneg_iff_posSemidef.mp (Tag.menu_nonneg fun _ => channel_pos r.1.nonneg _),
    (mute_trace _ _).trans (archive_density a r).2⟩

omit [DecidableEq I] in
theorem no_cross (W K : L → Operator I) (R : Operator I) :
    dot (blockDiagonal W) (archive K R)=dot (blockDiagonal W) (muted K R) := by
  simp [dot,Matrix.trace,Matrix.mul_apply,muted,blockDiagonal_apply,channel,
    archive_block,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq I] in
theorem mute_charge (x : A.IsHermitian) (c : Commute A R) (k : ∀ i, Commute A (K i)) :
    Commute (blockDiagonal (fun _ : L => A)) (muted K R) :=
  Tag.menu_commute fun i =>
    ((k i).mul_right c).mul_right (Order.reverse x x (k i).eq).symm

end ClockFlow.Partition
