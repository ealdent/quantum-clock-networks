import HorizontalGaugeRational

/-! # Measured convergence at each fixed angular scale

The regularizing index k varies independently of the statistic index j.
No uniform bound on the chart law or on derivatives is needed here. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Observations (μ : Measure Ω) where
  r : ℕ
  x : V
  v : V
  low : ℕ → Ω → Data
  high : ℕ → Ω → Data
  limU : Ω → Data
  limB : Ω → Data
  measU : ∀ k y, Measurable fun z => low k z y
  measB : ∀ k y, Measurable fun z => high k z y
  point : ∀ᵐ z ∂μ, (∀ y, Tendsto (fun k => low k z y) atTop (𝓝 (limU z y))) ∧
    (∀ y, Tendsto (fun k => high k z y) atTop (𝓝 (limB z y)))
  sound : ∀ᵐ z ∂μ, Sound r x v (limU z) (limB z)

theorem zero_limit {f : ℕ → Ω → ℝ} {g C : Ω → ℝ}
    (hc : Integrable C μ) (hm : ∀ k, AEStronglyMeasurable (f k) μ)
    (hb : ∀ k, ∀ᵐ z ∂μ, ‖f k z‖ ≤ C z)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun k => f k z) atTop (𝓝 (g z)))
    (he : ∀ k, ∫ z, f k z ∂μ = 0) :
    (∫ z, g z ∂μ) = 0 ∧ AEStronglyMeasurable g μ ∧ ∀ᵐ z ∂μ, ‖g z‖ ≤ C z := by
  have h := tendsto_integral_of_dominated_convergence C hm hc hb hl
  exact ⟨tendsto_nhds_unique h (by simp only [he]; exact tendsto_const_nhds),
    aestronglyMeasurable_of_tendsto_ae atTop hm hl,by
      filter_upwards [hl,ae_all_iff.mpr hb] with z hz h'
      exact le_of_tendsto hz.norm (Eventually.of_forall h')⟩

namespace Observations
variable (d : Observations μ)

def atLevel (j k : ℕ) (z : Ω) :=
  output d.r d.x d.v j (d.low k z) (d.high k z)

def fieldValue (j : ℕ) (z : Ω) := output d.r d.x d.v j (d.limU z) (d.limB z)

def target (z : Ω) := d.limU z d.x

theorem target_pos : ∀ᵐ z ∂μ, 0 < d.target z := by
  filter_upwards [d.sound] with z hz
  exact Signal.pos hz

theorem target_measurable : AEStronglyMeasurable d.target μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (d.measU k d.x).aestronglyMeasurable) ?_
  filter_upwards [d.point] with z hz
  exact hz.1 _

theorem atLevel_measurable (j k : ℕ) : Measurable (d.atLevel j k) :=
  output_measurable (d.measU k) (d.measB k) _ _ _ _

theorem atLevel_le (j k : ℕ) (z : Ω) :
    0 ≤ d.atLevel j k z ∧ d.atLevel j k z ≤ 1 := output_bound _ _ _ _ _ _

theorem atLevel_limit (j : ℕ) :
    ∀ᵐ z ∂μ, Tendsto (fun k => d.atLevel j k z) atTop (𝓝 (d.fieldValue j z)) := by
  filter_upwards [d.point] with z hz
  exact output_limit hz.1 hz.2 _ _ _ _

theorem fieldValue_limit :
    ∀ᵐ z ∂μ, Tendsto (fun j => d.fieldValue j z) atTop (𝓝 (clip (d.target z))) := by
  filter_upwards [d.sound] with z hz
  exact Signal.converges hz

/-- This conclusion concerns a pairing of one nonzero vector with
the putative generator. It does not require positivity everywhere. -/
theorem detect {p f : Ω → ℝ}
    (hn : ¬ p =ᵐ[μ] 0)
    (hi : Integrable f μ)
    (hf : ∀ᵐ z ∂μ, 0 ≤ f z ∧ (f z = 0 → p z = 0)) :
    (∫ z, f z ∂μ) ≠ 0 := by
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[μ] f from hf.mono fun _ hz => hz.1) hi).mp h
  apply hn
  filter_upwards [hz,hf] with z he h'
  exact h'.2 he

end Observations
#print axioms zero_limit
#print axioms Observations.atLevel_limit
#print axioms Observations.fieldValue_limit
end Kinetic
end ADM.MovingGauge.Horizontal
