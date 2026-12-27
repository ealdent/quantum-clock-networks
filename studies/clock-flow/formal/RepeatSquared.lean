import ClockFlow.RepeatStatic

/-! A discrepancy can be read on the same stationary source by one
conserving measurement, using no ordered pair of measurements. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def other (Z P : Operator I) := Zᴴ*P*Z

theorem other_sharp (p : IsStarProjection P) (z : Z ∈ unitary (Operator I)) :
    IsStarProjection (other Z P) := by
  constructor
  · change other Z P * other Z P=other Z P
    simp only [other,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z Zᴴ,after z,Matrix.one_mul,← Matrix.mul_assoc P P,
      show P*P=P from p.isIdempotentElem]
  change (other Z P)ᴴ=_
  simp only [other,conjTranspose_mul,conjTranspose_conjTranspose,
    show Pᴴ=P from p.isSelfAdjoint,Matrix.mul_assoc]

theorem other_here (a : P ∈ symmetries H) (z : allowed H Z) :
    other Z P ∈ symmetries H :=
  here_mul (here_mul (allowed_iff.mp z.adj).2 a) (allowed_iff.mp z).2

theorem relative_difference (z : Z ∈ unitary (Operator I)) (P : Operator I) :
    Z*P-P*Z=Z*(P-other Z P) := by
  rw [other,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,after z,Matrix.one_mul]

theorem unchanged_weight (z : Z ∈ unitary (Operator I)) (M : Operator I) :
    weight (Z*M)=weight M := by
  rw [weight,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ,before z,Matrix.mul_one]
  rfl

theorem static_reading (p : IsStarProjection P) (z : Z ∈ unitary (Operator I)) (r : 0 ≤ R) :
    disagree P Z R=dot R (gapEffect P (other Z P)) := by
  rw [← root_gram r,split_sign p,relative_difference z,Matrix.mul_assoc,unchanged_weight z,
    dot,gapEffect,weight,conjTranspose_mul,conjTranspose_sub,
    show Pᴴ=P from p.isSelfAdjoint,show (other Z P)ᴴ=other Z P from (other_sharp p z).isSelfAdjoint,
    trace_mul_cycle (CFC.sqrt R) _ _]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem one_question (a : P ∈ symmetries H) (p : IsStarProjection P) (z : allowed H Z) :
    ∃ F ∈ symmetries H, F ∈ Set.Icc 0 1 ∧ Commute F P ∧ Commute F (other Z P) ∧
      ∀ R, 0 ≤ R → disagree P Z R=dot R F := by
  have q := other_sharp p z.1
  exact ⟨_,closed_here a (other_here a z),⟨closed_pos p q,closed_le p q⟩,closed_first p q,
    closed_second p q,fun _ r => static_reading p z.1 r⟩

end ClockFlow.Repeat
