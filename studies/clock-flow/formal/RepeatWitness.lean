import ClockFlow.RepeatBorn

/-! Return the second question to the first coordinates using the
known comparison operation. It is impossible to get a mismatch on the
comparison. The alternative succeeds exactly outside a linear subspace. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def possibleSignal (H : D → Operator I) (R U V : Operator I) :=
  ∃ P ∈ symmetries H, IsStarProjection P ∧
    disagree P (Vᴴ*V) R=0 ∧ 0<disagree P (Vᴴ*U) R

theorem special_test (v : allowed H V) (r : 0 ≤ R) :
    possibleSignal H R U V ↔ ¬ hidden H R (Vᴴ*U) := by
  rw [possibleSignal,hidden_iff]
  push_neg
  refine exists_congr fun P => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p,_,m⟩
    exact ⟨p,mt (no_mismatch p r).mpr m.ne'⟩
  rintro ⟨p,k⟩
  refine ⟨p,?_,lt_of_le_of_ne (disagreement_nonneg p _ r)
    (Ne.symm (mt (no_mismatch p r).mp k))⟩
  rw [before v.1,no_mismatch p r,Matrix.one_mul,Matrix.mul_one]

theorem yes_bound (p : IsStarProjection P) (z : Z ∈ unitary (Operator I)) (r : 0 ≤ R) :
    disagree P Z R ≤ (trace R).re := by
  rw [← root_gram r,disagree,← compose,← compose,pass_norm p.one_sub,pass_norm p,
    trace_mul_comm]
  let M := CFC.sqrt R
  have n (X : Operator I) : weight (Z*X)=weight X := by
    rw [weight,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,before z,Matrix.mul_one]
    rfl
  simp only [Matrix.mul_assoc]
  change _ ≤ weight M
  linarith [split_left p (Z*(P*M)),split_left p (Z*((1-P)*M)),split_left p M,
    n (P*M),n ((1-P)*M),weight_nonneg (P*(Z*(P*M))),weight_nonneg ((1-P)*(Z*((1-P)*M)))]

end ClockFlow.Repeat
