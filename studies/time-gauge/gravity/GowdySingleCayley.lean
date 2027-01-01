import GowdySingleApprox

/-! # A binary instrument for a bounded symmetric physical operator

The two rational Kraus maps preserve squared norm in sum. They require
no bound on the occupations and no joint spectral calculus.
-/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] InnerProductSpace.complexToReal

structure Dial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  B : E →L[ℂ] E
  symm : ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ
  bound : ‖B‖ ≤ 1/2

namespace Dial
variable (D : Dial E)

def den : E →L[ℂ] E := 1 + D.B * D.B

omit [CompleteSpace E] in
theorem den_apply (x : E) : D.den x = x + D.B (D.B x) := rfl

omit [CompleteSpace E] in
theorem den_symm (x y : E) : ⟪D.den x,y⟫_ℂ = ⟪x,D.den y⟫_ℂ := by
  simp only [den_apply,inner_add_left,inner_add_right,D.symm]

omit [CompleteSpace E] in
theorem real_symm (x y : E) : ⟪D.B x,y⟫_ℝ = ⟪x,D.B y⟫_ℝ :=
  congrArg Complex.re (D.symm x y)

theorem den_unit : IsUnit D.den := by
  have h : ‖-(D.B * D.B)‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le ..).trans_lt ((mul_self_le_mul_self (norm_nonneg _) D.bound).trans_lt
      (by norm_num))
  simpa only [den,sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h

def res : E →L[ℂ] E := Ring.inverse D.den

@[simp] theorem den_res (x : E) : D.den (D.res x) = x := by
  rw [← ContinuousLinearMap.mul_apply,res,Ring.mul_inverse_cancel _ D.den_unit,
    ContinuousLinearMap.one_apply]

@[simp] theorem res_den (x : E) : D.res (D.den x) = x := by
  rw [← ContinuousLinearMap.mul_apply,res,Ring.inverse_mul_cancel _ D.den_unit,
    ContinuousLinearMap.one_apply]

theorem res_symm (x y : E) : ⟪D.res x,y⟫_ℂ = ⟪x,D.res y⟫_ℂ := by
  have h := D.den_symm (D.res x) (D.res y)
  rw [den_res,den_res] at h
  exact h.symm

theorem res_B (x : E) : D.res (D.B x) = D.B (D.res x) := by
  have h : D.den (D.B (D.res x)) = D.B x := by
    conv_rhs => rw [← D.den_res x]
    rw [den_apply,den_apply,map_add]
  rw [← h,res_den]

/-- Cosine and sine of twice the operator arctangent. -/
def kraus : Bool → (E →L[ℂ] E)
  | false => (2 : ℝ) • D.res - 1
  | true => (2 : ℝ) • (D.B * D.res)

omit [CompleteSpace E] in
theorem kraus_false (x : E) : D.kraus false x = (2:ℝ) • D.res x - x := rfl

omit [CompleteSpace E] in
theorem kraus_true (x : E) : D.kraus true x = (2:ℝ) • D.B (D.res x) := rfl

theorem kraus_symm (b : Bool) (x y : E) :
    ⟪D.kraus b x,y⟫_ℂ = ⟪x,D.kraus b y⟫_ℂ := by
  cases b
  · simp only [kraus_false,← Complex.coe_smul,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,D.res_symm]
  · simp only [kraus_true,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      D.symm,D.res_symm,D.res_B]

theorem res_norm (x : E) : ‖D.res x‖ ≤ ‖x‖ := by
  have h : ⟪D.res x,x⟫_ℝ = ‖D.res x‖^2 + ‖D.B (D.res x)‖^2 := by
    conv_lhs => rhs; rw [← D.den_res x]
    rw [den_apply,inner_add_right,←real_symm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have he := (le_abs_self _).trans (abs_real_inner_le_norm (D.res x) x)
  nlinarith only [he,h,sq_nonneg ‖D.B (D.res x)‖,norm_nonneg (D.res x),norm_nonneg x]

theorem kraus_unit (x : E) : ∑ b, ‖D.kraus b x‖^2 = ‖x‖^2 := by
  have h : ⟪D.res x,x⟫_ℝ = ‖D.res x‖^2 + ‖D.B (D.res x)‖^2 := by
    conv_lhs => rhs; rw [← D.den_res x]
    rw [den_apply,inner_add_right,←real_symm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [Fintype.sum_bool,kraus_false,kraus_true,norm_sub_sq_real,real_inner_smul_left,h,
    norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Dial

def dial (i : ℕ) (a : Pair) (u : ℝ) : Dial Physical.fixed :=
  ⟨meter i a u,meter_symm i a u,meter_bound i a u⟩

#print axioms Dial.kraus_symm
#print axioms Dial.kraus_unit
#print axioms Dial.res_norm

end ADM.Gowdy.Single
