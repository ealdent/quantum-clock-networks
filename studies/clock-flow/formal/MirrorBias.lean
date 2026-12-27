import ClockFlow.MirrorSupport

/-! The real part of a reduced cross term determines every rejection probability. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

theorem from_cross (s : GroundRelation.density S) (u : U ∈ unitary (Operator I))
    (c : C ∈ unitary (Operator J)) :
    bias (error U C S)=(trace (forget (remote I C*S)*Uᴴ)).re := by
  change bias (loss (here J U) (remote I C) (CFC.sqrt S))=_
  rw [angle (normalized s) (MirrorOrder.local_unit J u) (remote_unit I c),
    pairing,conjTranspose_mul,trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_assoc (remote I C),
    Repeat.root_gram s.1.nonneg,← Unseen.trace_forget,
    MirrorOrder.adj,MirrorOrder.right]

theorem trace_law (u : U ∈ unitary (Operator I)) (r : GroundRelation.density R) (z : ℂ) :
    (trace ((z • (U*R))*Uᴴ)).re=z.re := by
  rw [Matrix.smul_mul,trace_smul,trace_mul_cycle,before u,Matrix.one_mul,r.2,smul_eq_mul,mul_one]

omit [DecidableEq J] in
theorem traced (M : Matrix I J ℂ) (C : Operator J) :
    forget (remote I C*Tag.state M)=(M*Cᵀ)*Mᴴ := by
  have p := Tag.ket_product (1:Operator I) Cᵀ M
  rw [transpose_transpose,Matrix.one_mul] at p
  rw [remote,Tag.state,← Matrix.mul_assoc,p,Unseen.reduce_pair]

end ClockFlow.MirrorRegion
