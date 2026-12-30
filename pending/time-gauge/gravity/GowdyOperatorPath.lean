import GowdyOperatorVacuum

/-!
# Continuous vacuum change with divergent difference quotients
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

variable {s a t : ℝ}

theorem change_continuous (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (changeVector s a) t := by
  have hm := (meanChange_deriv hs ha ht).continuousAt
  have hp := pairEmbedding.continuous.continuousAt.comp (pairVector_continuous hs ha ht)
  exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hm)).smul
    continuousAt_const).add (continuousAt_const.smul hp)

theorem pair_lower (c : ℂ) (v : Pairs) :
    2 * ‖v‖ ≤ ‖c • Physical.vacuum + (2:ℂ) • pairEmbedding v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pythagoras]
  · rw [norm_smul,norm_smul,Complex.norm_ofNat,LinearIsometry.norm_map]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [inner_smul_left,inner_smul_right,pairEmbedding_orthogonal,mul_zero,mul_zero]

/-- An arbitrary scalar adjustment of the vacuum expectation leaves the
created pairs unchanged. No regularity of the adjustment is assumed. -/
def adjusted (s a : ℝ) (c : ℝ → ℂ) (t : ℝ) :=
  c t • Physical.vacuum + (2:ℂ) • pairEmbedding (pairVector s a t)

theorem adjusted_slope_lower (s a t u : ℝ) (c : ℝ → ℂ) :
    2 * ‖slope (pairVector s a) t u‖ ≤ ‖slope (adjusted s a c) t u‖ := by
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : adjusted s a c u - adjusted s a c t =
      (c u - c t) • Physical.vacuum +
        (2:ℂ) • pairEmbedding (pairVector s a u - pairVector s a t) := by
    rw [adjusted,adjusted,map_sub]
    module
  rw [h]
  exact pair_lower _ _

theorem adjusted_slope_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (c : ℝ → ℂ) :
    Tendsto (fun u => ‖slope (adjusted s a c) t u‖) (𝓝[≠] t) atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [(slope_diverges hs ha ht).eventually (eventually_ge_atTop (C/2))] with u hu
  exact le_trans ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp hu)
    (adjusted_slope_lower s a t u c)

theorem change_slope_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun u => ‖slope (changeVector s a) t u‖) (𝓝[≠] t) atTop :=
  adjusted_slope_diverges hs ha ht (fun u => 2 * (meanChange s a u:ℂ))

theorem change_not_differentiable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (changeVector s a) t := by
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop (change_slope_diverges hs ha ht) _
    (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).norm

theorem adjusted_coefficient_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (c : ℝ → ℂ)
    (i : ℕ) : HasDerivAt (fun u => ⟪physicalPair i,adjusted s a c u⟫_ℂ)
      (2 * (raw (freq i) s t).pair) t := by
  refine ((integrated_pair_deriv (freq_pos i) s ha ht).const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [adjusted,inner_add_right,inner_smul_right,pair_orthogonal',pairEmbedding_component,
    pairVector_apply hs ha hu,mul_zero,zero_add]

theorem no_weak_derivative (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (c : ℝ → ℂ) :
    ¬∃ v : fixed, ∀ w : fixed, HasDerivAt (fun u => ⟪w,adjusted s a c u⟫_ℂ) ⟪w,v⟫_ℂ t := by
  rintro ⟨v,hv⟩
  exact no_instant_vector hs ht ⟨v,fun i =>
    (hv (physicalPair i)).unique (adjusted_coefficient_deriv hs ha ht c i)⟩

#print axioms change_continuous
#print axioms pair_lower
#print axioms adjusted_slope_diverges
#print axioms change_slope_diverges
#print axioms change_not_differentiable
#print axioms adjusted_coefficient_deriv
#print axioms no_weak_derivative
end ADM.Gowdy.Operator
