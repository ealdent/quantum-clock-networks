import ClockFlow.PartitionLift

/-! One possibly disturbing sharp reading is possible precisely when
the retained system alone can read the whole label. This holds even
when summing all amplitudes does not give a unitary. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def oneReader (K : L → Operator I) (R : Operator I) (p : L) :=
  fill (support (branch K R)) p

theorem from_apart (a : Tag.complete K) (r : GroundRelation.density R)
    (n : ∀ i j, i≠j → branch K R i * branch K R j=0) (p : L) :
    Sharp (oneReader K R p) ∧ Recall.error (branch K R) (oneReader K R p)=0 := by
  have h := source_of a r
  have c := (support_pieces h.pos n).fill_sharp p
  exact ⟨c,selected a r c (fill_reads (support_reads h.add h.pos n) h.add p)⟩

theorem one_explanation (t : ∑ i, K i=U) (a : Tag.complete K) (r : GroundRelation.density R)
    (d : readable K R) (p : L) :
    Sharp (oneReader K R p) ∧ archive K R=archive (oneReader K R p) (channel U R) := by
  obtain ⟨c,e⟩ := from_apart a r (apart_of_readable a r d) p
  exact ⟨c,full_reader a r t c e⟩

theorem single_iff [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    single K R ↔ readable K R := by
  refine ⟨single_implies_readable a r,fun d => ?_⟩
  exact ⟨_,_,one_explanation rfl a r d (Classical.arbitrary L)⟩

theorem retained_iff [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    single K R ↔ ∀ i j, i≠j → branch K R i * branch K R j=0 := by
  rw [single_iff a r]
  refine ⟨apart_of_readable a r,fun n => ?_⟩
  obtain ⟨c,e⟩ := from_apart a r n (Classical.arbitrary L)
  exact ⟨_,c.parent,e⟩

theorem single_stays (x : A.IsHermitian) (c : Commute A R)
    (k : ∀ i, Commute A (K i)) (p i : L) : Commute A (oneReader K R p i) :=
  fill_stays (support_stays x (W:=branch K R)
    (fun j => ((k j).mul_right c).mul_right (Order.reverse x x (k j).eq).symm)) p i

end ClockFlow.Partition
