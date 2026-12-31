import SliceNoiseBase

/-! # Cost of compressing a commuting pair, including readout errors -/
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

variable {A B : F →L[ℂ] F}

theorem compress_commutator_eq (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) :
    compress J A * compress J B - compress J B * compress J A =
      (leak J B)† ∘L leak J A - (leak J A)† ∘L leak J B := by
  rw [leak_product,leak_product,isSelfAdjoint_iff'.mp ha,isSelfAdjoint_iff'.mp hb,hc.eq]
  abel

theorem compress_commutator (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) :
    ‖compress J A * compress J B - compress J B * compress J A‖ ≤
      2 * ‖leak J A‖ * ‖leak J B‖ := by
  rw [compress_commutator_eq J ha hb hc]
  refine (norm_sub_le _ _).trans ((add_le_add (opNorm_comp_le _ _)
    (opNorm_comp_le _ _)).trans ?_)
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

theorem compress_commutator_sq (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) :
    ‖compress J A * compress J B - compress J B * compress J A‖^2 ≤
      4 * ‖intrinsic J A‖ * ‖intrinsic J B‖ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (compress_commutator J ha hb hc) 2).trans ?_
  rw [intrinsic_norm J ha,intrinsic_norm J hb]
  exact le_of_eq (by ring)

private theorem bracket_bound {R : Type*} [NormedRing R] (P Q : R) :
    ‖P * Q - Q * P‖ ≤ 2 * ‖P‖ * ‖Q‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  exact le_of_eq (by ring)

/-- The target and the comparison rate need not themselves be self-adjoint. -/
theorem compress_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) (X W : E →L[ℂ] E) :
    ‖X * W - W * X‖ ≤ 2 * ‖leak J A‖ * ‖leak J B‖ +
      2 * ‖X - compress J A‖ * ‖W‖ + 2 * ‖compress J A‖ * ‖W - compress J B‖ := by
  have he : X * W - W * X =
      (compress J A * compress J B - compress J B * compress J A) +
      ((X - compress J A) * W - W * (X - compress J A)) +
      (compress J A * (W - compress J B) - (W - compress J B) * compress J A) := by
    simp only [mul_sub,sub_mul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (compress_commutator J ha hb hc)
      (bracket_bound _ _))) (bracket_bound _ _))

#print axioms compress_commutator_eq
#print axioms compress_commutator
#print axioms compress_commutator_sq
#print axioms compress_error
end ADM.Slice
