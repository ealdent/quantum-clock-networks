import ClockFlow.TwinWeight

/-! At certainty the two projections have complementary action on
the range of the source, even when the readable question fails to commute
with the source. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

theorem complement_square (p : IsStarProjection P) (q : IsStarProjection Q) :
    gapEffect P (1-Q)=1-gapEffect P Q := by
  rw [closed p q.one_sub,closed p q,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul]
  abel

theorem certainty (r : 0 ≤ R) (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (m : disagree P U R=mass R) :
    U*P*R=(1-P)*U*R := by
  let Q := other U P
  have q := other_sharp p u
  have a : dot R (gapEffect P (1-Q))=0 := by
    rw [complement_square p q,Answer.dot_symm,Answer.dot_sub,Answer.dot_symm,dot_max,
      Answer.dot_symm (gapEffect _ _) R,← static_reading p u r,m,sub_self]
  have b := dot_zero r (closed_pos p q.one_sub) a
  have h : (P-(1-Q))ᴴ=P-(1-Q) := by
    rw [conjTranspose_sub,show Pᴴ=P from p.isSelfAdjoint,show (1-Q)ᴴ=1-Q from q.one_sub.isSelfAdjoint]
  have s : (P-(1-Q))*R=0 := (conjTranspose_mul_self_mul_eq_zero _ _).mp (by rw [h]; exact b)
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at s
  have t : U*Q=P*U := by rw [show Q=Uᴴ*P*U from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,after u,
    Matrix.one_mul]
  rw [Matrix.mul_assoc U P,s,Matrix.mul_sub,← Matrix.mul_assoc U Q,t,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]

end ClockFlow.Twin
