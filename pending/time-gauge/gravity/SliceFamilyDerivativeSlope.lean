import SliceDirectContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Norm differentiation of multiplication operators, from uniform scalar rates -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set Pair Shift
open scoped Topology ContDiff BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

namespace Sampled

/-- A mean value representation for a two-sided time difference quotient. -/
private theorem slope {f g : ℝ → ℝ} (h : ∀ s, HasDerivAt f (g s) s)
    (t : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ∃ u : ℝ, dist u t ≤ |v| ∧ v⁻¹ * (f (t+v) - f t) = g u := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  rcases lt_or_gt_of_ne hv with hn|hp
  · obtain ⟨u,⟨hl,hu⟩,he⟩ :=
      exists_hasDerivAt_eq_slope f g (show t+v < t by linarith) hc.continuousOn (fun s _ => h s)
    refine ⟨u,?_,?_⟩
    · rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hu),abs_of_neg hn]
      linarith
    rw [he,show t-(t+v) = -v by ring,div_neg,← neg_div,neg_sub,div_eq_mul_inv,mul_comm]
  obtain ⟨u,⟨hl,hu⟩,he⟩ :=
    exists_hasDerivAt_eq_slope f g (show t < t+v by linarith) hc.continuousOn (fun s _ => h s)
  refine ⟨u,?_,?_⟩
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hl), abs_of_pos hp]
    linarith
  rw [he,add_sub_cancel_left,div_eq_mul_inv,mul_comm]

/-- The scalar time derivative, already continuous in the supremum norm,
is the operator norm derivative after multiplication. -/
theorem norm_rate (Y Z : ℝ → ℝ →ᵇ ℂ) (f g : ℝ → ℝ → ℝ)
    (hY : ∀ s r, Y s r = (f r s : ℂ)) (hZ : ∀ s r, Z s r = (g r s : ℂ))
    (hd : ∀ r s, HasDerivAt (f r) (g r s) s)
    (hc : Continuous (fun s => multiplier (Z s))) (t : ℝ) :
    HasDerivAt (fun s => multiplier (Y s)) (multiplier (Z t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with v hv hn
  change v ≠ 0 at hv
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hn
  rw [dist_eq_norm,← Complex.coe_smul,← map_sub,← map_smul,← map_sub,multiplier_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro r
  obtain ⟨u,hu,he⟩ := slope (hd r) t hv
  have hh := h (hu.trans_lt hn)
  rw [dist_eq_norm,← map_sub,multiplier_norm] at hh
  rw [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sub_apply,smul_eq_mul,hY,hY,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,he,← hZ,← BoundedContinuousFunction.sub_apply]
  exact ((Z u - Z t).norm_coe_le_norm r).trans hh.le

#print axioms norm_rate
end Sampled
end ADM.Slice.Family
