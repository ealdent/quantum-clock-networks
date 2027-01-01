import SliceLeakBase

/-! # Sharp control from one intertwining error -/
noncomputable section
namespace ADM.Slice.Leak
open Pair ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)
  {A B : Op F} {Y W : Op E}

/-- The second observable can be arbitrary and need not preserve the range of J. -/
theorem initial_eq (ha : IsSelfAdjoint A) (hy : IsSelfAdjoint Y) (hc : Commute A B) :
    Y * compress J B - compress J B * Y =
      (J.toContinuousLinearMap†) ∘L (B ∘L mismatch J A Y) -
        (mismatch J A Y)† ∘L (B ∘L J.toContinuousLinearMap) := by
  have hd : (mismatch J A Y)† =
      (J.toContinuousLinearMap†) ∘L A - Y ∘L (J.toContinuousLinearMap†) := by
    rw [mismatch,map_sub,adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp ha,
      isSelfAdjoint_iff'.mp hy]
  rw [hd]
  ext x
  have eq : A (B (J x)) = B (A (J x)) := DFunLike.congr_fun hc.eq (J x)
  simp only [sub_apply,mul_apply,comp_apply,mismatch_apply,map_sub,compress_apply,
    LinearIsometry.coe_toContinuousLinearMap,eq]
  abel

theorem initial (ha : IsSelfAdjoint A) (hy : IsSelfAdjoint Y) (hc : Commute A B) :
    ‖Y * compress J B - compress J B * Y‖ ≤ 2 * ‖mismatch J A Y‖ * ‖B‖ := by
  rw [initial_eq J ha hy hc]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_iso_adj_comp J _).trans (opNorm_comp_le _ _))
    ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (norm_comp_iso J B)
      (norm_nonneg _)))).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

theorem initial_contraction (ha : IsSelfAdjoint A) (hy : IsSelfAdjoint Y)
    (hc : Commute A B) (hB : ‖B‖ ≤ 1) :
    ‖Y * compress J B - compress J B * Y‖ ≤ 2 * ‖mismatch J A Y‖ :=
  (initial J ha hy hc).trans (mul_le_of_le_one_right (by positivity) hB)

/-- If the later observable is only approximately compressed, the estimate
    uses its readout error but still no second intertwining error. -/
theorem initial_target (ha : IsSelfAdjoint A) (hy : IsSelfAdjoint Y)
    (hc : Commute A B) (W : Op E) :
    ‖Y * W - W * Y‖ ≤
      2 * ‖mismatch J A Y‖ * ‖B‖ + 2 * ‖Y‖ * ‖W - compress J B‖ := by
  have he : Y * W - W * Y = (Y * compress J B - compress J B * Y) +
      (Y * (W - compress J B) - (W - compress J B) * Y) := by
    rw [mul_sub,sub_mul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (initial J ha hy hc) ?_)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  exact le_of_eq (by ring)

theorem initial_error (ha : IsSelfAdjoint A) (hy : IsSelfAdjoint Y)
    (hc : Commute A B) (hB : ‖B‖ ≤ 1) (hY : ‖Y‖ ≤ 1) {ε δ : ℝ}
    (hi : ‖mismatch J A Y‖ ≤ ε) (hw : ‖W - compress J B‖ ≤ δ) :
    ‖Y * W - W * Y‖ ≤ 2 * (ε + δ) := by
  refine (initial_target J ha hy hc W).trans ?_
  rw [mul_add,mul_assoc,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hB).trans hi)
      (by norm_num))
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hY).trans hw)
      (by norm_num))

#print axioms initial_eq
#print axioms initial
#print axioms initial_contraction
#print axioms initial_target
#print axioms initial_error
end ADM.Slice.Leak
