import ClockFlow.CoherenceCubic

/-! A constant mismatch effect fixes the angle between the two
ranges. No assumption on the rank of the input is required. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

omit [DecidableEq L] in
theorem transfer (K : L → Operator I) (S : Operator (I × L))
    (h : ((stack K)ᴴ*S*stack K)*((stack K)ᴴ*S*stack K)=t • (1:Operator I)) :
    rangeTest K*(S*rangeTest K*S)*rangeTest K=t • rangeTest K := by
  have e := congrArg (fun A => stack K*A*(stack K)ᴴ) h
  simpa only [rangeTest,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul] using e

omit [DecidableEq I] in
theorem reverse_transfer (J : Operator I) (h : E*(J*E*J)*E=t • E) :
    (J*E*J)*E*(J*E*J)=t • (J*E*J) := by
  have e := congrArg (fun A => J*A*J) h
  simpa only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul] using e

theorem constant_angle (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (h : gapEffect P (other U P)=m • (1:Operator I)) :
    let E := rangeTest (actual P U)
    let S := Answer.reflect (system P)
    E*(S*E*S)*E=(1-m)^2 • E := by
  apply transfer
  rw [on_input p u,squared p (other_sharp p u),h,show (1:Operator I)-m • 1=(1-m) • 1
    from by rw [sub_smul,one_smul],Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    smul_smul,sq]

theorem homogeneous (r : GroundRelation.density R) (p : IsStarProjection P)
    (u : U ∈ unitary (Operator I)) (h : gapEffect P (other U P)=m • (1:Operator I)) :
    disagree P U R=m := by
  rw [static_reading p u r.1.nonneg,h,scale_score,dot_max,mass,r.2,Complex.one_re,mul_one]

end ClockFlow.Coherence
