import ModularTime.AreaTest

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z w : ℂ}

def factor (z : ℂ) := Real.sqrt (1/(1+odds z))

omit [CompleteSpace H] in
theorem factor_sq (a : ‖z‖ < 1) : factor z^2 = 1/(1+odds z) := by
  have t := odds_pos a
  exact Real.sq_sqrt (by positivity)

omit [CompleteSpace H] in
theorem factor_small (a : ‖z‖ < 1) : factor z^2 ≤ 1 := by
  rw [factor_sq a]
  exact div_le_self (by norm_num) (by linarith [odds_pos a])

theorem weighted_norm (a : ‖z‖ < 1) (x : H) :
    ‖atten C.g (factor z) (C.augmented z x)‖^2 =
      ‖C.leg z x‖^2 + ‖C.mismatch z x‖^2/(1+odds z) := by
  have e := (C.acts (member.mpr a.le)).2.1 x
  have m : ⟪C.leg z x,-(phase z*C.mismatch z x) • C.g⟫_ℂ = 0 := by
    rw [inner_smul_right,flip e,mul_zero]
  rw [atten_sq C.ground,factor_sq a,formula,inner_add_right,e,zero_add,inner_smul_right,
    C.ground,mul_one,norm_mul,unit_phase a,one_mul,← sub_neg_eq_add,← neg_smul,
    orth_norm m,norm_smul,norm_neg,mul_pow,C.norm_ground,norm_mul,unit_phase a]
  ring

theorem norm_small (a : ‖z‖ < 1) :
    ‖(atten C.g (factor z)).comp (C.augmented z)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.comp_apply,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [weighted_norm _ a]
  have s : 0 < 1+odds z := by linarith [odds_pos a]
  have t := (div_le_iff₀ s).mpr ((C.mismatch_bound a x).trans_eq (mul_comm _ _))
  linarith [(C.acts (member.mpr a.le)).2.2 x]

end Frame

end ModularTime.Comparison.Noise
end
