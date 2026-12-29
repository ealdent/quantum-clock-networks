import GowdyRenormVector

/-!
# Nowhere norm differentiability of the integrated creation coefficient

Every finite projection has a derivative. The sum of their squared
derivatives diverges. Finite-dimensional lower bounds give divergence
of the full difference quotient along every approach.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set MeasureTheory Filter Finset
open UV (freq freq_pos)
open scoped Topology
set_option maxHeartbeats 890000

variable {s a t u : ℝ}

theorem slope_component (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hu : 0 < u) (n : ℕ) :
    slope (pairVector s a) t u n =
      slope (fun b => (integrated (freq n) s a b).pair) t u := by
  rw [slope_def_module,slope_def_module]
  have e := Measure.ae_count_iff.mp (Lp.coeFn_smul ((u-t)⁻¹)
    (pairVector s a u - pairVector s a t)) n
  have h := Measure.ae_count_iff.mp (Lp.coeFn_sub (pairVector s a u) (pairVector s a t)) n
  rw [e,Pi.smul_apply,h,Pi.sub_apply,pairVector_apply hs ha hu,pairVector_apply hs ha ht]

theorem slope_component_limit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    Tendsto (fun u => slope (pairVector s a) t u n) (𝓝[≠] t) (𝓝 (raw (freq n) s t).pair) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (integrated_pair_deriv (freq_pos n) s ha ht)
  refine h.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u hu
  exact (slope_component hs ha ht hu n).symm

theorem slope_square_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun u => ‖slope (pairVector s a) t u‖^2) (𝓝[≠] t) atTop := by
  have he : Tendsto (fun N => ∑ n ∈ range N, ‖(raw (freq n) s t).pair‖^2) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)).mp (pair_not_summable hs ht)
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨N,hN⟩ := (he.eventually (eventually_gt_atTop C)).exists
  have h : Tendsto (fun u => ∑ n ∈ range N, ‖slope (pairVector s a) t u n‖^2)
      (𝓝[≠] t) (𝓝 (∑ n ∈ range N, ‖(raw (freq n) s t).pair‖^2)) :=
    tendsto_finset_sum _ (fun n _ => (slope_component_limit hs ha ht n).norm.pow 2)
  filter_upwards [h.eventually (lt_mem_nhds hN)] with u hu
  rw [pairs_norm]
  exact (le_of_lt hu).trans ((pairs_summable _).sum_le_tsum (range N) (fun _ _ => sq_nonneg _))

theorem slope_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun u => ‖slope (pairVector s a) t u‖) (𝓝[≠] t) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [(slope_square_diverges hs ha ht).eventually (eventually_ge_atTop (C^2))] with u hu
  exact le_of_sq_le_sq hu (norm_nonneg _)

theorem pairVector_not_differentiable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (pairVector s a) t := by
  intro h
  exact not_tendsto_nhds_of_tendsto_atTop (slope_diverges hs ha ht) _
    (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).norm

theorem pairPower_ratio (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun u => pairPower s t u / (u-t)^2) (𝓝[≠] t) atTop := by
  refine (slope_square_diverges hs ht ht).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with u hu
  rw [slope_def_module,pairVector_sub hs ht ht hu,norm_smul,mul_pow,norm_inv,
    Real.norm_eq_abs,inv_pow,sq_abs,pairVector_norm hs ht hu]
  ring

#print axioms slope_component
#print axioms slope_component_limit
#print axioms slope_square_diverges
#print axioms slope_diverges
#print axioms pairVector_not_differentiable
#print axioms pairPower_ratio
end ADM.Gowdy.Renorm
