import ClockFlow.PartitionComplete

/-! The construction is canonical on the occupied space. Any
additional Hermitian symmetry shared by source and rows survives. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def reader (K : L → Operator I) (R : Operator I) (p : L) := fill (support (row K R)) p

omit [DecidableEq L] in
theorem rows_apart (k : resolves K) (a : Tag.complete K) (r : 0 ≤ R)
    (g : positiveRows K R) :
    ∀ i j, i≠j → row K R i * row K R j=0 :=
  orthogonal (total k R) g (purity a (nonneg_iff_posSemidef.mp r).isHermitian g)

theorem reads (k : resolves K) (a : Tag.complete K) (r : 0 ≤ R)
    (g : positiveRows K R) (p : L) : Sharp (reader K R p) ∧ ∀ i, reader K R p i * R=K i*R := by
  have h := rows_apart k a r g
  exact ⟨(support_pieces g h).fill_sharp p,
    fill_reads (support_reads (total k R) g h) (total k R) p⟩

theorem reader_stays (x : A.IsHermitian) (c : Commute A R)
    (z : ∀ i, Commute A (K i)) (p i : L) : Commute A (reader K R p i) :=
  fill_stays (support_stays x (W:=row K R) (fun j => (z j).mul_right c)) p i

omit [DecidableEq L] in
theorem quiet_of_rows (r : R.IsHermitian) (c : Sharp C)
    (g : positiveRows K R) (v : ∀ i, C i*R=K i*R) : quiet C R := by
  intro i
  have b : (C i*R)ᴴ=C i*R := by
    rw [v i]
    exact (nonneg_iff_posSemidef.mp (g i)).isHermitian.eq
  rw [conjTranspose_mul,r.eq,show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint] at b
  exact b.symm

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem same_occupied (r : R.IsHermitian) (v : ∀ i, C i*R=K i*R) :
    archive K R=archive C R := by
  have z (j : L) : R*(C j)ᴴ=R*(K j)ᴴ := by
    simpa only [conjTranspose_mul,r.eq] using congrArg Matrix.conjTranspose (v j)
  ext ⟨i,l⟩ ⟨j,b⟩ : 1
  rw [archive_block,archive_block,← v,Matrix.mul_assoc,Matrix.mul_assoc,z]

end ClockFlow.Partition
