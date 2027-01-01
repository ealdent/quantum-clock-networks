import OscillatorApproxHigh

/-! # Detecting a one-particle component via its generator action -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


theorem generator_field (m : ℝ) (L f : R) :
    generator m L (field f) = (m:ℂ) • field (L*f) := by
  have h := number_field L f 1
  simp only [mul_one,d_one,smul_zero,sub_zero,number_one,mul_zero,add_zero] at h
  rw [generator,LinearMap.smul_apply,h]

private theorem lower (m : ℝ) (L : R) (p q : P)
    (h : ‖embed (generator m L (generator m L p))‖ ≤ |m| * ‖embed (generator m L p)‖) :
    ‖embed (generator m L p)‖ ≤
      |m| * ‖embed q - embed p‖ + ‖embed (generator m L q)‖ := by
  let w := generator m L p
  have e : ⟪embed w,embed w⟫_ℂ =
      ⟪embed (generator m L w),embed p - embed q⟫_ℂ +
      ⟪embed w,embed (generator m L q)⟫_ℂ := by
    rw [inner_sub_right,generator_symmetric m L w p,generator_symmetric m L w q,sub_add_cancel]
  by_cases hz : embed w = 0
  · change ‖embed w‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have a : ‖embed w‖ ^ 2 ≤
      ‖embed w‖ * (|m| * ‖embed q - embed p‖ + ‖embed (generator m L q)‖) := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),e]
    apply (RCLike.re_le_norm _).trans
    apply (norm_add_le _ _).trans
    rw [mul_add,norm_sub_rev (embed q)]
    apply add_le_add _ (norm_inner_le_norm _ _)
    apply (norm_inner_le_norm _ _).trans
    rw [←mul_assoc,mul_comm _ |m|]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [sq] at a
  exact le_of_mul_le_mul_left a (norm_pos_iff.mpr hz)

theorem initial_action (m : ℝ) (L f : R) :
    generator m L (1 + field f) = (m:ℂ) • field (L*f) := by
  rw [map_add,generator_vacuum,zero_add,generator_field]

theorem packet_action_norm (m c : ℝ) (σ₀ σ L : R) :
    ‖embed (generator m L (onCore m c σ₀ σ (1 + field σ₀)))‖ =
      |m| * ‖embed (field (L*σ₀))‖ := by
  rw [←onCore_generator,←state_core,state_norm,initial_action,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs]

theorem packet_action_lower (m c : ℝ) (σ₀ σ L : R) (q : P)
    (h : ∀ x, |eval x L| ≤ 1) :
    |m| * ‖embed (field (L*σ₀))‖ ≤
      |m| * ‖embed q - packet m c σ₀ σ‖ + ‖embed (generator m L q)‖ := by
  rw [←packet_action_norm m c σ₀ σ L,packet_state,state_core]
  apply lower
  rw [←onCore_generator,←onCore_generator,←state_core,←state_core,
    state_norm,state_norm,initial_action,map_smul,generator_field,map_smul,map_smul,map_smul,
    norm_smul,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (field_contract _ _ h) (abs_nonneg _)) (abs_nonneg _)

#print axioms packet_action_norm
#print axioms packet_action_lower
end ADM.Quantum.HalfFock.Oscillator.Approx
