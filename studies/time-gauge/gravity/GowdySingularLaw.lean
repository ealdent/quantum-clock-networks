import GowdySingularWeak
import GowdyPhysicalLaw
import GowdyUVEnsemble

/-! # The limiting law of residual-invariant squared amplitudes

Use a single reference product of standard Gaussians to realize each
individual distribution. This coupling proves convergence of laws.
It does not assert simultaneous quantum measurement at different times. -/
noncomputable section
namespace ADM.Gowdy.Singular
open Physical Position₂ Filter MeasureTheory ProbabilityTheory
open Weyl (Time)
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 205000

def scale (s t : Time) (i : ℕ) := Real.sqrt ((Fock.transfer s t i).position / 2)

def rescale (s t : Time) (i : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (scale s t i * ·) (scale s t i * ·)

def coupling (s t : Time) (z : Config) : Config := fun i => rescale s t i (z i)

theorem rescale_measurable (s t : Time) (i : ℕ) : Measurable (rescale s t i) := by
  unfold rescale
  fun_prop

theorem coupling_measurable (s t : Time) : Measurable (coupling s t) :=
  measurable_pi_lambda _ fun i => (rescale_measurable s t i).comp (measurable_pi_apply i)

theorem rescale_law (s t : Time) (i : ℕ) :
    UV.pairNoise.map (rescale s t i) = (marginal s t i).prod (marginal s t i) := by
  have h : Measurable (scale s t i * ·) := measurable_id'.const_mul _
  have he : (gaussianReal 0 1).map (scale s t i * ·) = marginal s t i := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,marginal]
    congr 1
    exact Subtype.ext (Real.sq_sqrt (by unfold UV.Step.position; positivity))
  rw [rescale,UV.pairNoise,← Measure.map_prod_map _ _ h h,he]

theorem coupling_law (s t : Time) :
    UV.ensemble.map (coupling s t) = distribution s t := by
  unfold coupling UV.ensemble
  rw [distribution_eq,Measure.infinitePi_map_pi _ (rescale_measurable s t)]
  congr 1
  exact funext (rescale_law s t)

theorem scale_zero (s : Time) (i : ℕ) : Tendsto (fun t => scale s t i) atBot (𝓝 0) := by
  have hp : Tendsto (fun t => (Fock.transfer s t i).position) atBot (𝓝 0) :=
    (scaled_position (UV.freq i) s.val).comp time_limit
  simpa only [scale,zero_div,Real.sqrt_zero] using (hp.div_const 2).sqrt

theorem coupling_zero (s : Time) (z : Config) :
    Tendsto (fun t => coupling s t z) atBot (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have ht := ((scale_zero s i).mul_const (z i).1).prodMk_nhds
    ((scale_zero s i).mul_const (z i).2)
  simpa only [coupling,rescale,Prod.map_apply,zero_mul,Pi.zero_apply,Prod.mk_zero_zero] using ht

theorem amplitudes_zero (s : Time) (z : Config) :
    Tendsto (fun t => amplitudes (coupling s t z)) atBot (𝓝 0) := by
  have ha : Continuous amplitudes := by unfold amplitudes Weyl.radius; fun_prop
  have hz : amplitudes 0 = 0 := by ext i; simp [amplitudes,Weyl.radius]
  simpa only [Function.comp_def,hz] using (ha.tendsto 0).comp (coupling_zero s z)

/-- Every bounded measurable test continuous at zero converges to its
value at the zero sequence. In particular this includes every bounded
continuous test for weak convergence of probability measures. -/
theorem amplitude_law_zero (s : Time) (F : (ℕ → ℝ) → ℝ)
    (hm : Measurable F) (hc : ContinuousAt F 0) {C : ℝ} (hb : ∀ r, ‖F r‖ ≤ C) :
    Tendsto (fun t => ∫ r, F r ∂(distribution s t).map amplitudes) atBot (𝓝 (F 0)) := by
  have he (t : Time) : (∫ r, F r ∂(distribution s t).map amplitudes) =
      ∫ z, F (amplitudes (coupling s t z)) ∂UV.ensemble := by
    rw [integral_map amplitudes_measurable.aemeasurable hm.aestronglyMeasurable,
      ← coupling_law]
    exact integral_map (μ := UV.ensemble) (coupling_measurable s t).aemeasurable
      (hm.comp amplitudes_measurable).aestronglyMeasurable
  simp_rw [he]
  have h : Tendsto (fun t => ∫ z, F (amplitudes (coupling s t z)) ∂UV.ensemble)
      atBot (𝓝 (∫ _z : Config, F 0 ∂UV.ensemble)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun z =>
        hb _) (integrable_const _) (ae_of_all _ fun z => ?_)
    · exact (hm.comp (amplitudes_measurable.comp (coupling_measurable s t))).aestronglyMeasurable
    · exact hc.tendsto.comp (amplitudes_zero s z)
  simpa using h

#print axioms coupling_law
#print axioms amplitudes_zero
#print axioms amplitude_law_zero
end ADM.Gowdy.Singular
