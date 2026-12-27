import ClockFlow.PartitionForcing

/-! Compare three distinct demands. The same finite test of the
record applies whether the sum of amplitudes is unitary or not. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

omit [DecidableEq L] in
theorem fit_parts (z : staticFit K R) : single K R ∧ diagonal K R := by
  obtain ⟨C,S,c,x,e⟩ := z
  refine ⟨⟨_,_,c,e⟩,?_⟩
  intro i j n
  rw [blocks_of_equal e]
  exact sharp_diagonal c x i j n

theorem undisturbed_iff [Nonempty L] (t : ∑ i, K i=U) (a : Tag.complete K)
    (r : GroundRelation.density R) :
    staticFit K R ↔ readable K R ∧ unread K R=channel U R := by
  constructor
  · intro z
    exact ⟨single_implies_readable a r (fit_parts z).1,agrees t (fit_parts z).2⟩
  rintro ⟨d,q⟩
  obtain ⟨c,e⟩ := from_apart a r (apart_of_readable a r d) (Classical.arbitrary L)
  have f := full_reader a r t c e
  rw [← q] at f
  exact ⟨_,_,c,Recall.resident (source_of a r) c.parent e,f⟩

theorem two_conditions [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    staticFit K R ↔ single K R ∧ diagonal K R := by
  refine ⟨fit_parts,fun ⟨e,b⟩ => ?_⟩
  exact (undisturbed_iff rfl a r).mpr ⟨single_implies_readable a r e,agrees rfl b⟩

theorem diagonal_enough [Nonempty L] (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I))
    (a : Tag.complete K) (r : GroundRelation.density R) (d : diagonal K R) :
    readable K R := ((undisturbed_iff t a r).mp ((absence t u a r.1.nonneg).mpr d)).1

end ClockFlow.Partition
