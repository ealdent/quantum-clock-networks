import ClockFlow.PartitionRead

/-! An unresolved identity and a complete coherent record make three
conditions equivalent, including on a singular source. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

theorem constructed (k : resolves K) (a : Tag.complete K) (r : 0 ≤ R)
    (g : positiveRows K R) (p : L) :
    Sharp (reader K R p) ∧ quiet (reader K R p) R ∧ archive K R=archive (reader K R p) R := by
  have t := (nonneg_iff_posSemidef.mp r).isHermitian
  obtain ⟨c,v⟩ := reads k a r g p
  exact ⟨c,quiet_of_rows t c g v,same_occupied t v⟩

theorem positive_iff [Nonempty L] (k : resolves K) (a : Tag.complete K) (r : 0 ≤ R) :
    positiveRows K R ↔ explains K R :=
  ⟨fun g => ⟨_,constructed k a r g (Classical.arbitrary L)⟩,
    fun e => rows_of_diagonal k r (diagonal_of_explains e)⟩

theorem exact_iff [Nonempty L] (k : resolves K) (a : Tag.complete K) (r : 0 ≤ R) :
    diagonal K R ↔ explains K R :=
  ⟨fun b => (positive_iff k a r).mp (rows_of_diagonal k r b),diagonal_of_explains⟩

omit [DecidableEq L] in
theorem forced (k : resolves K) (t : resolves T) (e : archive K R=archive T S) (i : L) :
    K i*R=T i*S := by
  rw [← row_sum k,← row_sum t]
  exact sum_congr rfl fun j _ => blocks_of_equal e i j

omit [DecidableEq L] in
theorem unique_input (k : resolves K) (t : resolves T) (e : archive K R=archive T S) :
    R=S := by
  calc
    R = ∑ i, row K R i := (total k R).symm
    _ = ∑ i, row T S i := sum_congr rfl fun i _ => forced k t e i
    _ = S := total t S

end ClockFlow.Partition
