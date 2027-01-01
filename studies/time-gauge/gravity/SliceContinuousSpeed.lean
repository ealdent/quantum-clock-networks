import SliceContinuousSecant
import SliceContinuousDominance

/-! # Linear control of the sharpness of the normal speed -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

variable (r : Tilt Ω)

theorem Tilt.norm_le : ‖r.f‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro ξ
  rw [Real.norm_eq_abs,abs_of_pos (r.pos ξ)]
  exact r.le_one ξ

/-- A linear bound uniform over arbitrary normalized readouts and Hilbert
spaces. The lower bound on the speed is the only conditioning parameter. -/
theorem Readout.speed_error (ha : r.a ≤ 1) :
    ‖D.defect r.f r.f‖ ≤ ‖D.defect r.f r.g‖ / r.a := by
  have h := Dominance.bound r.ha ha (D.self r.f) (D.location ha r.range)
    (D.weighted_self r.f _) (D.weighted_pos _ _ r.positive_weight)
    (D.weighted_self r.f (r.reciprocal ^ 2)) (D.weighted_pos _ _ (fun ξ =>
      (show 0 ≤ r.reciprocal ξ ^ 2 from sq_nonneg _)))
    (D.weighted_self r.f r.reciprocal) (D.weighted_pos _ _
      (fun ξ => zero_le_one.trans (r.ge_one ξ)))
  have hu := h.2.2
  rw [cubic_identity] at hu
  have ht := D.weighted_floor r.f r.reciprocal one_pos r.ge_one
  rw [one_mul] at ht
  refine (ht.trans hu).trans (div_le_div_of_nonneg_right ?_ r.ha.le)
  have hf := (D.avg_norm r.f).trans r.norm_le
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [pow_succ,sq]
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
    (mul_le_one₀ hf (norm_nonneg _) hf)) (norm_nonneg _) hf)

#print axioms Tilt.norm_le
#print axioms Readout.speed_error

end ContinuousMeter

end ADM.Slice
