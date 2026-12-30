import GravJointRateChern

/-! # Weak countable additivity of the lifted Chern projections -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Cone.KG.Observe.Measurement (project project_inner restrict_norm)

theorem thetaEvent_inner {S : Set ℝ} (hs : MeasurableSet S) (v w : Space) :
    ⟪v,thetaEvent hs w⟫_ℂ = ∫ t, ⟪v t,project μ hs (w t)⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [thetaEvent_ae hs w] with t h
  rw [h]

private theorem partial_bound (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (v w : Weighted) (s : Finset ℕ) :
    ‖∑ i ∈ s, ⟪v,project μ (hA i) w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := by
  let h := s.measurableSet_biUnion (fun i _ => hA i)
  have e : ⟪v,project μ h w⟫_ℂ = ∑ i ∈ s, ⟪v,project μ (hA i) w⟫_ℂ := by
    simp_rw [project_inner]
    exact integral_biUnion_finset s (fun i _ => hA i) (fun _ _ _ _ hij => hd hij)
      (fun _ _ => (L2.integrable_inner (𝕜:=ℂ) v w).integrableOn)
  rw [← e]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (restrict_norm h w) (norm_nonneg v))

theorem thetaEvent_countable (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (v w : Space) :
    HasSum (fun i => ⟪v,thetaEvent (hA i) w⟫_ℂ)
      ⟪v,thetaEvent (MeasurableSet.iUnion hA) w⟫_ℂ := by
  let F (i : ℕ) (t : ℝ) := ⟪v t,project μ (hA i) (w t)⟫_ℂ
  have hint (i : ℕ) : Integrable (F i) μ := by
    refine (L2.integrable_inner (𝕜:=ℂ) v (thetaEvent (hA i) w)).congr ?_
    filter_upwards [thetaEvent_ae (hA i) w] with t ht
    rw [ht]
  simp_rw [thetaEvent_inner]
  change HasSum (fun i => ∫ t, F i t ∂μ)
    (∫ t, ⟪v t,project μ (MeasurableSet.iUnion hA) (w t)⟫_ℂ ∂μ)
  simp only [HasSum,← integral_finset_sum _ (fun n _ => hint n)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖v t‖ * ‖w t‖) ?_ ?_ ((Lp.memLp v).norm.integrable_mul (Lp.memLp w).norm) ?_
  · exact Eventually.of_forall fun s =>
      s.aestronglyMeasurable_fun_sum fun n _ => (hint n).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun t =>
      partial_bound A hA hd (v t) (w t) s
  · filter_upwards with t
    change HasSum (fun i => ⟪v t,project μ (hA i) (w t)⟫_ℂ)
      ⟪v t,project μ (MeasurableSet.iUnion hA) (w t)⟫_ℂ
    simp_rw [project_inner]
    exact hasSum_integral_iUnion hA hd (L2.integrable_inner (𝕜:=ℂ) (v t) (w t)).integrableOn

#print axioms thetaEvent_inner
#print axioms thetaEvent_countable
end ADM.Quantum.GravJoint.Rate
