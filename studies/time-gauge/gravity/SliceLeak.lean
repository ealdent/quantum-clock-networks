import SliceLeakInitial

/-! # Observable and intertwining errors for commuting dilations -/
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

/-- The two contraction assumptions are deliberately asymmetric. No norm
    assumption on B or Y is needed in this decomposition. -/
theorem pair (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hA : ‖A‖ ≤ 1) (hW : ‖W‖ ≤ 1) (Y : Op E) :
    ‖Y * W - W * Y‖ ≤ 2 * ‖leak J A‖ * ‖leak J B‖ +
      2 * (‖Y - compress J A‖ + ‖W - compress J B‖) := by
  refine (compress_error J ha hb hc Y W).trans ?_
  rw [add_assoc,mul_add]
  exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_right (by positivity) hW)
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) ((norm_compress J A).trans hA)) (norm_nonneg _)))

theorem bound (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hA : ‖A‖ ≤ 1) (hW : ‖W‖ ≤ 1) {α β ε δ : ℝ}
    (hα : ‖leak J A‖ ≤ α) (hβ : ‖leak J B‖ ≤ β)
    (hε : ‖Y - compress J A‖ ≤ ε) (hδ : ‖W - compress J B‖ ≤ δ) :
    ‖Y * W - W * Y‖ ≤ 2 * α * β + 2 * (ε + δ) := by
  refine (pair J ha hb hc hA hW Y).trans (add_le_add ?_ ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hα (by norm_num)) hβ (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans hα))
  · exact mul_le_mul_of_nonneg_left (add_le_add hε hδ) (by norm_num)

/-- Intrinsic positive defects give squared leakage bounds directly. -/
theorem variance_bound (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hA : ‖A‖ ≤ 1) (hW : ‖W‖ ≤ 1) {α β ε δ : ℝ}
    (ha₀ : 0 ≤ α) (hb₀ : 0 ≤ β)
    (hα : ‖intrinsic J A‖ ≤ α^2) (hβ : ‖intrinsic J B‖ ≤ β^2)
    (hε : ‖Y - compress J A‖ ≤ ε) (hδ : ‖W - compress J B‖ ≤ δ) :
    ‖Y * W - W * Y‖ ≤ 2 * α * β + 2 * (ε + δ) := by
  rw [intrinsic_norm J ha] at hα
  rw [intrinsic_norm J hb] at hβ
  exact bound J ha hb hc hA hW (by nlinarith only [hα,ha₀])
    (by nlinarith only [hβ,hb₀]) hε hδ

/-- Compare an arbitrary physical operator against a single compressed
    contraction, charging leakage and only the initial readout error. -/
theorem one (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hB : ‖B‖ ≤ 1) (Y : Op E) :
    ‖Y * compress J B - compress J B * Y‖ ≤
      2 * (‖Y - compress J A‖ + ‖leak J A‖ * ‖leak J B‖) := by
  have h := compress_error J ha hb hc Y (compress J B)
  rw [sub_self,norm_zero,mul_zero,add_zero] at h
  refine h.trans ?_
  rw [mul_add,← mul_assoc,add_comm]
  exact add_le_add (mul_le_of_le_one_right (by positivity) ((norm_compress J B).trans hB)) le_rfl

theorem one_bound (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hB : ‖B‖ ≤ 1) {α β ε : ℝ}
    (hα : ‖leak J A‖ ≤ α) (hβ : ‖leak J B‖ ≤ β) (hε : ‖Y - compress J A‖ ≤ ε) :
    ‖Y * compress J B - compress J B * Y‖ ≤ 2 * (ε + α * β) :=
  (one J ha hb hc hB Y).trans (mul_le_mul_of_nonneg_left (add_le_add hε
    (mul_le_mul hα hβ (norm_nonneg _) ((norm_nonneg _).trans hα))) (by norm_num))

/-- For unrestricted Y, the single initial mismatch still suffices.
    The estimate improves from 4 to 2 for self-adjoint Y by
    `initial_contraction`. -/
theorem arbitrary_initial (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B)
    (hB : ‖B‖ ≤ 1) (Y : Op E) :
    ‖Y * compress J B - compress J B * Y‖ ≤ 4 * ‖mismatch J A Y‖ := by
  obtain ⟨hα,hε⟩ := mismatch_bounds J A Y
  refine (one_bound J ha hb hc hB hα ((norm_leak J B).trans hB) hε).trans ?_
  exact le_of_eq (by ring)

#print axioms ADM.Slice.compress_commutator_eq
#print axioms ADM.Slice.compress_commutator
#print axioms pair
#print axioms bound
#print axioms variance_bound
#print axioms one
#print axioms one_bound
#print axioms arbitrary_initial
end ADM.Slice.Leak
