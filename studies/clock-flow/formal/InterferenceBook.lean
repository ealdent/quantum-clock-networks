import ClockFlow.InterferenceBound

/-! Retain only the command and answer, including all phases. Positivity follows from a partial trace. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Coherence (superpose)

def reduced (X : Operator (I × L)) : Operator L := Matrix.of fun a b => trace (Unseen.block X a b)

omit [DecidableEq I] [DecidableEq L] in
theorem reduced_ok {X : Operator (I × L)} (x : GroundRelation.density X) :
    GroundRelation.density (reduced X) := by
  constructor
  · have m : reduced X=∑ i, X.submatrix (fun a => (i,a)) (fun b => (i,b)) := by
      ext a b : 1
      simp only [reduced,Unseen.block,trace,diag_apply,of_apply,Matrix.sum_apply,submatrix_apply]
    rw [m,← nonneg_iff_posSemidef]
    exact sum_nonneg fun i _ => (x.1.submatrix (fun a => (i,a))).nonneg
  exact (Unseen.trace_blocks X).trans x.2

def book (K T : L → Operator I) (R : Operator I) := reduced (archive (superpose K T) R)

omit [DecidableEq L] in
theorem book_ok (k : complete K) (t : complete T) (r : GroundRelation.density R) :
    GroundRelation.density (book K T R) :=
  reduced_ok (Order.archive_density (Coherence.normalized k t) r)

omit [DecidableEq I] [DecidableEq L] in
omit [Fintype L] in
theorem join (K T : L → Operator I) (R : Operator I) (i j : L) :
    book K T R (true,i) (false,j)=(1/2:ℂ)*cross K T R i j := by
  simp only [book,reduced,of_apply,Unseen.built,superpose,if_true,Bool.false_eq_true,
    if_false,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    smul_eq_mul,cross]
  rw [← mul_assoc,Commands.half]

end ClockFlow.Interference
