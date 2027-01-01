import MovingGaugeDensity
import MovingGaugeGenerator

/-! # From the Gaussian coordinate bounds to a graph estimate -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure E} {O : Set E} {K : E → H} {J M B : ℝ}

variable {j : H →L[ℝ] E} [IsProbabilityMeasure μ]

/-- Hellinger distance squared, without the optional factor of one half. -/
def hellinger (μ ν : Measure E) : ℝ :=
  ∫ x, (Real.sqrt (likelihood ν μ x) - 1)^2 ∂μ

theorem Series.hellinger_bound (G : Series μ j J) (h : Small Set.univ K B M)
    (hb : B^2 ≤ 1/2) (hd : M^2*J ≤ 1/2) :
    hellinger μ (imageLaw μ Set.univ j K) ≤ 4*(B^2+M^2*J) := by
  have hJ : 0 ≤ J := (sq_nonneg _).trans (G.W 0).small
  have hlt : M^2*J < 1 := by linarith
  have hmeas : Measurable (fun x => x + j (K x)) :=
    measurable_id.add (j.continuous.measurable.comp h.measurable)
  haveI : IsProbabilityMeasure (imageLaw μ Set.univ j K) := by
    unfold imageLaw
    rw [Measure.restrict_univ]
    exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
  exact ((G.dual h hlt).hellinger (price_pos B hlt)).2.trans (price_small hb hd (by positivity))

open Slice Slice.GroupLaw

/-- Any strongly continuous implementation dominated on one state by
the transported square roots has that state in its generator domain.
This includes the square-root implementation and equivariant factors. -/
theorem Series.graph {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : ℝ → Slice.Pair.Op Y} {v : Y} {B M : ℝ} {k : ℝ → E → H}
    (G : Series μ j J) (hu : GroupLaw U)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), Small Set.univ (k t) (B*|t|) (M*|t|))
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), ‖U t v-v‖^2 ≤ hellinger μ (imageLaw μ Set.univ j (k t))) :
    ∃ u : ↥(domain U), u.val = v ∧ ‖energy U u‖ ≤ 2*Real.sqrt (B^2+M^2*J) := by
  refine in_domain hu (by positivity) ?_
  have hJ : 0 ≤ J := (sq_nonneg _).trans (G.W 0).small
  have hb : ∀ᶠ t : ℝ in 𝓝 0, (B*|t|)^2 ≤ 1/2 := by
    have ht := (show Continuous (fun t : ℝ => (B*|t|)^2) by fun_prop).continuousAt (x:=0)
    filter_upwards [ht (Iio_mem_nhds (b:=(1/2:ℝ)) (by norm_num))] with t hv
    exact le_of_lt hv
  have hd : ∀ᶠ t : ℝ in 𝓝 0, (M*|t|)^2*J ≤ 1/2 := by
    have ht := (show Continuous (fun t : ℝ => (M*|t|)^2*J) by fun_prop).continuousAt (x:=0)
    filter_upwards [ht (Iio_mem_nhds (b:=(1/2:ℝ)) (by norm_num))] with t hv
    exact le_of_lt hv
  filter_upwards [hs,hv,hb,hd] with t ht hw hb' hd'
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (hw.trans (G.hellinger_bound ht hb' hd')).trans_eq ?_
  rw [mul_pow (2 * _),mul_pow (2:ℝ),Real.sq_sqrt (by positivity)]
  ring

#print axioms Series.hellinger_bound
#print axioms Series.graph
end ADM.MovingGauge
