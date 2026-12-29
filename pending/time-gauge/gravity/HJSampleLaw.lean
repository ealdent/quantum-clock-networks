import HJSampleProduct
import HJSampleStrong

/-!
# A variance coefficient from one idealized infinite mode sample

The estimator is a measurable function of the observations alone. Distinct
limiting coefficients give mutually singular laws on the full sequence space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ADM.Quantum.HJ.Sample

/-- A single probability-one set of standard noise sequences works simultaneously
for every scale with a limiting variance coefficient. -/
theorem noise_all_scales :
    ∀ᵐ ω ∂noise, ∀ (σ : ℕ → ℝ) (L : ℝ),
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L) →
      Tendsto (statistic (scale σ ω)) atTop (𝓝 L) :=
  all_scales_ae (ξ := fun n y => y n) (μ := noise)
    (fun n => (measurable_pi_apply n).aemeasurable) noise_eval
    (fun _ _ h => noise_independent.indepFun h)

variable {σ τ : ℕ → ℝ} {L M : ℝ}

/-- Almost sure convergence under the law of the observed field. -/
theorem recover (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L)) :
    ∀ᵐ y ∂law σ, Tendsto (statistic y) atTop (𝓝 L) := by
  unfold law
  rw [ae_map_iff (measurable_scale σ).aemeasurable (measurable_event L)]
  exact noise_all_scales.mono fun _ hω => hω σ L h

theorem event_full (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L)) :
    law σ (event L) = 1 :=
  (mem_ae_iff_prob_eq_one (measurable_event L)).mp (recover h)

theorem event_null (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L))
    (hne : L ≠ M) : law σ (event M) = 0 :=
  measure_mono_null (fun _ hy hz => Set.disjoint_left.1 (event_disjoint hne) hz hy)
    (ae_iff.mp (recover h))

theorem estimate_ae (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L)) :
    ∀ᵐ y ∂law σ, estimate y = L :=
  (recover h).mono fun _ hy => estimate_eq hy

theorem estimate_law (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L)) :
    (law σ).map estimate = Measure.dirac L := by
  rw [Measure.map_congr (show estimate =ᵐ[law σ] (fun _ => L) from estimate_ae h),
    Measure.map_const, measure_univ, one_smul]

theorem singular (hσ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L))
    (hτ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * τ n ^ 2) atTop (𝓝 M))
    (hne : L ≠ M) : law σ ⟂ₘ law τ :=
  ⟨event M, measurable_event M, event_null hσ hne, ae_iff.mp (recover hτ)⟩

#print axioms noise_all_scales
#print axioms recover
#print axioms event_full
#print axioms event_null
#print axioms estimate_ae
#print axioms estimate_law
#print axioms singular

end ADM.Quantum.HJ.Sample
