import SliceReductionProject

/-! # A closed convex test on the translated orbit of one vector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

def skewBall (w : F) (R : ℝ) := {v : F | ‖⟪v,w⟫_ℂ - ⟪w,v⟫_ℂ‖ ≤ R}

omit [CompleteSpace F] in
theorem skew_closed (w : F) (R : ℝ) : IsClosed (skewBall w R) :=
  isClosed_le (by fun_prop : Continuous (fun v : F => ‖⟪v,w⟫_ℂ - ⟪w,v⟫_ℂ‖)) continuous_const

omit [CompleteSpace F] in
theorem skew_convex (w : F) (R : ℝ) : Convex ℝ (skewBall w R) := by
  intro u hu v hv a b ha hb hab
  simp only [skewBall,mem_setOf_eq] at hu hv ⊢
  rw [inner_add_left,inner_add_right,add_sub_add_comm,
    inner_smul_left_eq_smul,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    inner_smul_right_eq_smul,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,hab,one_mul])

variable {A B : Op E}

theorem comm_form (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (v : E) :
    ⟪v,(A*B-B*A) v⟫_ℂ = ⟪A v,B v⟫_ℂ - ⟪B v,A v⟫_ℂ := by
  rw [sub_apply,mul_apply,mul_apply,inner_sub_right]
  exact congrArg₂ (· - ·) (ha.isSymmetric v (B v)).symm (hb.isSymmetric v (A v)).symm

theorem reduced_form (J : E →ₗᵢ[ℂ] F) {P Q : Op F}
    (ha : IsSelfAdjoint P) (hb : IsSelfAdjoint Q) (v : E) :
    ⟪v,(compress J P * compress J Q - compress J Q * compress J P) v⟫_ℂ =
      ⟪J (compress J P v),Q (J v)⟫_ℂ - ⟪Q (J v),J (compress J P v)⟫_ℂ := by
  rw [comm_form (compress_selfAdjoint J ha) (compress_selfAdjoint J hb),compress_apply J Q,
    adjoint_inner_right,adjoint_inner_left]
  rfl
#print axioms skew_closed
#print axioms skew_convex
#print axioms comm_form
#print axioms reduced_form

end Reduction

end ADM.Slice
