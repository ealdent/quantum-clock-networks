import ClockFlow.RepeatTrace

/-! The probability of getting different answers to the same sharp
question across the relative unitary. Keep both alternatives. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def disagree (P Z R : Operator I) :=
  dot (channel Z (channel P R)) (1-P) + dot (channel Z (channel (1-P) R)) P

omit [DecidableEq I] in
theorem pass_norm (h : IsStarProjection P) (X M : Operator I) :
    dot (channel X (M*Mᴴ)) P=weight (P*X*M) := by
  rw [dot,born_projection h,← compose,weight,trace_mul_comm,conjTranspose_mul,channel]
  simp only [Matrix.mul_assoc]

theorem split_sign (p : IsStarProjection P) (Z M : Operator I) :
    disagree P Z (M*Mᴴ)=weight ((Z*P-P*Z)*M) := by
  have q : (((1-P)*Z*P)*M)ᴴ * ((P*Z*(1-P))*M)=0 := by
    simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
      show Pᴴ=P from p.isSelfAdjoint,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1-P) P,p.one_sub_mul_self]
    simp
  rw [disagree,← compose,← compose,pass_norm p.one_sub,pass_norm p,
    ← Matrix.mul_assoc (1-P) Z,← Matrix.mul_assoc P Z,← weight_sub q,
    ← Matrix.sub_mul]
  congr 2
  noncomm_ring

omit [DecidableEq I] in
theorem gram_kernel (X M : Operator I) :
    X*M=0 ↔ X*(M*Mᴴ)=0 := by
  rw [← Matrix.mul_assoc]
  constructor
  · intro h
    rw [h,Matrix.zero_mul]
  intro h
  apply weight_zero.mp
  rw [weight,trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc,h]
  simp

theorem root_gram (r : 0 ≤ R) : CFC.sqrt R * (CFC.sqrt R)ᴴ=R := by
  rw [show (CFC.sqrt R)ᴴ=CFC.sqrt R from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _),
    CFC.sqrt_mul_sqrt_self _ r]

theorem no_mismatch (p : IsStarProjection P) (r : 0 ≤ R) :
    disagree P Z R=0 ↔ Z*P*R=P*Z*R := by
  conv_lhs => rw [← root_gram r,split_sign p]
  rw [weight_zero,gram_kernel,root_gram r,Matrix.sub_mul,sub_eq_zero]

theorem disagreement_nonneg (p : IsStarProjection P) (Z : Operator I) (r : 0 ≤ R) :
    0 ≤ disagree P Z R := by
  rw [← root_gram r,split_sign p]
  exact weight_nonneg _

end ClockFlow.Repeat
