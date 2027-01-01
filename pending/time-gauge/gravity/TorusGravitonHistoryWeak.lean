import TorusGravitonHistoryExpect

/-! # Convergence to the diagonal coupling -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

structure Concentrates (μ : Measure ℝ) (q : ℝ → Experiment) : Prop where
  valid : ∀ h > 0, (q h).Valid
  accurate : ∀ᵐ t ∂μ, ∀ ε > 0, Tendsto (fun h => (q h).tail ε t) (𝓝[>] (0:ℝ)) (𝓝 0)

variable {q : ℝ → Experiment} {μ : Measure ℝ} {g : ℝ × ℝ → ℝ} {M : ℝ}


theorem Concentrates.value (p : Concentrates μ q) (hb : ∀ x, |g x| ≤ M)
    (hc : ∀ᵐ t ∂μ, ContinuousAt (fun y => g (t,y)) t) :
    ∀ᵐ t ∂μ, Tendsto (fun h => (q h).value g t) (𝓝[>] (0:ℝ)) (𝓝 (g (t,t))) := by
  filter_upwards [p.accurate,hc] with t ht hc'
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hc' (δ/2) (half_pos hδ)
  have hlim := (ht ε hε).const_mul (2*M)
  rw [mul_zero] at hlim
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (half_pos hδ))]
    with h hh hh'
  rw [Real.dist_eq]
  have step (y : ℝ) (hy : |y-t| < ε) : |g (t,y)-g (t,t)| < δ/2 := by
    simpa only [Real.dist_eq] using he (show dist y t < ε by rwa [Real.dist_eq])
  refine ((p.valid h hh).expectation_error hb (half_pos hδ) step).trans_lt ?_
  exact (add_lt_add_left hh' _).trans_eq (add_halves δ)

/-- Convergence holds even for tests only continuous in the second variable at
the diagonal for almost every sampled scale. -/
theorem Concentrates.diagonal [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ M)
    (hc : ∀ᵐ t ∂μ, ContinuousAt (fun y => g (t,y)) t) :
    Tendsto (fun h => ∫ x, g x ∂(q h).joint μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, g (t,t) ∂μ)) := by
  have hi : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable ((q h).value g) μ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ((p.valid h hh).value_meas hg).aestronglyMeasurable
  have hbound : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᵐ t ∂μ, ‖(q h).value g t‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact (p.valid h hh).value_bound hb t
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => M) hi hbound
    (integrable_const M) (p.value hb hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact ((p.valid h hh).integral hg hb).symm

theorem Concentrates.weak [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ M) :
    Tendsto (fun h => ∫ x, g x ∂(q h).joint μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, g (t,t) ∂μ)) :=
  p.diagonal hg.measurable hb (ae_of_all _ fun _ =>
    (hg.comp (continuous_const.prodMk continuous_id)).continuousAt)

/-- Test-function form of weak convergence of the measured marginal to the
prior. No stationarity assumption enters the choice of the prior. -/
theorem Concentrates.marginal [IsProbabilityMeasure μ] (p : Concentrates μ q)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun h => ∫ y, f y ∂((q h).joint μ).map Prod.snd)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t, f t ∂μ)) := by
  refine (p.weak (hf.comp continuous_snd) (fun x => hb x.2)).congr' ?_
  exact Eventually.of_forall fun h =>
    (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm

#print axioms Concentrates.diagonal
#print axioms Concentrates.weak
#print axioms Concentrates.marginal

end ADM.Quantum.Osgood.Pair.History
