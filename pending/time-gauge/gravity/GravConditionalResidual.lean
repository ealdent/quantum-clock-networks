import GravConditionalBalance

/-! # The exact residual of the uncorrected two-term equation -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open HalfFock.Dilation (corrected corrected_apply euler_apply evolution_symmetric)

private theorem skew (p q : ℂ[X]) :
    ⟪WJ (corrected p),WJ q⟫_ℂ + ⟪WJ p,WJ (corrected q)⟫_ℂ = 0 := by
  have e := evolution_symmetric p q
  rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,neg_mul] at e
  apply (mul_eq_zero.mp (show Complex.I * _ = 0 from ?_)).resolve_left Complex.I_ne_zero
  rw [mul_add,e,neg_add_cancel]

/-- The exponential law has variance one, derived from the skew identity
at the first polynomial and symmetry of the coordinate. -/
theorem centered_norm : ‖WJ (1-X)‖ = ‖WJ 1‖ := by
  have m₁ : ⟪WJ 1,WJ X⟫_ℂ = ⟪WJ X,WJ 1⟫_ℂ := by
    simpa only [Complex.ofReal_one,one_smul,mul_one] using
      (energy_poly 1 1).symmetric (energy_poly 1 1)
  have m₂ : ⟪WJ 1,WJ (X*X)⟫_ℂ = ⟪WJ X,WJ X⟫_ℂ := by
    simpa only [Complex.ofReal_one,one_smul,mul_one] using
      (energy_poly 1 X).symmetric (energy_poly 1 1)
  have e := skew 1 X
  simp only [corrected_apply,euler_apply,derivative_X,derivative_one,mul_zero,zero_add,
    mul_one,sub_mul,one_mul,map_add,map_smul,map_sub,inner_add_right,inner_smul_left,
    inner_smul_right,inner_sub_left,inner_sub_right,map_div₀,map_one,map_ofNat,m₁,m₂] at e
  have h : ⟪WJ (1-X),WJ (1-X)⟫_ℂ = ⟪WJ 1,WJ 1⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,m₁]
    linear_combination -e
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact h

theorem envelope_norm (k : ℝ) : ‖state k - varianceState k‖ = 1 := by
  rw [← twist_state,varianceState,← map_sub,LinearIsometryEquiv.norm_map,J_one,
    ← tensor_sub_left,norm_tensor,← map_sub,centered_norm,← norm_tensor,← J_one,J_unit]

theorem residual_norm (k : ℝ) : ‖momentumState k + (k:ℂ) • thetaState k‖ = 3/4 := by
  rw [eq_neg_of_add_eq_zero_left (balance k),norm_neg,norm_smul,
    norm_mul,Complex.norm_I,envelope_norm]
  norm_num

#print axioms centered_norm
#print axioms envelope_norm
#print axioms residual_norm
end ADM.Quantum.GravJoint.Conditional
