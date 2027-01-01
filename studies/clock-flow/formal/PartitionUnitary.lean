import ClockFlow.PartitionTransport

/-! A sharp account might propose a different source. Keeping every
quantum block forces that source to be exactly the unresolved output. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def staticFit (K : L → Operator I) (R : Operator I) :=
  ∃ C S, Sharp C ∧ quiet C S ∧ archive K R=archive C S

omit [DecidableEq L] in
theorem forced_source (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I)) (c : Sharp C)
    (e : archive K R=archive C S) : channel U R=S :=
  unique_input (align_total t u) c.full ((align_archive K R u).trans e)

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem channel_pos (r : 0 ≤ R) (U : Operator I) : 0 ≤ channel U R :=
  ((nonneg_iff_posSemidef.mp r).mul_mul_conjTranspose_same U).nonneg

omit [DecidableEq L] in
theorem fit_iff (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I)) (R : Operator I) :
    staticFit K R ↔ explains (align K U) (channel U R) := by
  rw [explains,align_archive K R u]
  constructor
  · rintro ⟨C,S,c,x,e⟩
    rw [forced_source t u c e]
    exact ⟨C,c,x,e⟩
  rintro ⟨C,c,x,e⟩
  exact ⟨C,_,c,x,e⟩

theorem absence [Nonempty L] (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I))
    (a : Tag.complete K) (r : 0 ≤ R) :
    staticFit K R ↔ diagonal K R := by
  rw [fit_iff t u,← exact_iff (align_total t u) (align_complete a u) (channel_pos r _)]
  simp only [diagonal,align_block K R u]

theorem by_rows [Nonempty L] (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I))
    (a : Tag.complete K) (r : 0 ≤ R) :
    staticFit K R ↔ ∀ i, 0 ≤ K i*R*Uᴴ := by
  rw [fit_iff t u,← positive_iff (align_total t u) (align_complete a u) (channel_pos r _)]
  simp only [positiveRows,align_row K R u]

end ClockFlow.Partition
