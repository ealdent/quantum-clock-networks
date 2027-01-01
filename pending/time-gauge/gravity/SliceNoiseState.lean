import SliceNoiseBounds

/-! # Vector-level intrinsic variances and uncertainty of a compressed pair -/
noncomputable section
namespace ADM.Slice
open scoped InnerProduct
open ContinuousLinearMap
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)
open scoped InnerProductSpace

variable {A B : F →L[ℂ] F}

/-- For unit x this is the excess second moment in the dilation relative
to the compressed observable, evaluated in the same state. -/
theorem intrinsic_state (ha : IsSelfAdjoint A) (x : E) :
    (⟪x,intrinsic J A x⟫_ℂ).re = ‖leak J A x‖^2 := by
  rw [← compress_variance J ha,comp_apply,adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (leak J A x)

theorem compress_state (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) (x : E) :
    ‖⟪x,(compress J A * compress J B - compress J B * compress J A) x⟫_ℂ‖ ≤
      2 * ‖leak J A x‖ * ‖leak J B x‖ := by
  rw [compress_commutator_eq J ha hb hc,sub_apply,comp_apply,comp_apply,inner_sub_right,
    adjoint_inner_right,adjoint_inner_right]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  exact le_of_eq (by ring)

/-- State-dependent variant. No uniformity in x and no supremum over
measurement states is required to force this much excess second moment. -/
theorem compress_state_sq (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) (x : E) :
    ‖⟪x,(compress J A * compress J B - compress J B * compress J A) x⟫_ℂ‖^2 ≤
      4 * (⟪x,intrinsic J A x⟫_ℂ).re * (⟪x,intrinsic J B x⟫_ℂ).re := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (compress_state J ha hb hc x) 2).trans ?_
  rw [intrinsic_state J ha,intrinsic_state J hb]
  exact le_of_eq (by ring)

#print axioms intrinsic_state
#print axioms compress_state_sq
end ADM.Slice
