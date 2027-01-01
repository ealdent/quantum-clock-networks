import HorizontalGaugeCovariance

/-! # Singular metric translations, including random translations

The sample type has no prescribed structure beyond measurability.
The two endpoint observations can be arbitrarily coupled. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

variable {ρ : Measure V} [IsProbabilityMeasure ρ] {r : ℕ} {p : Profile r}
    {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ι → V → ℝ} {T : Ω → Ω}

def Good (p : Profile r) (F : ι → V → ℝ) : Prop := ∀ i, ∃ J, Typical p (F i) J
def Quiet (r : ℕ) (F G : ι → V → ℝ) : Prop := ∀ i, SmoothError r (F i - G i)

theorem separated {f g : ι → V → ℝ}
    (hr : ρ ≪ volume) (hf : Good p f) (hg : Good p g) (he : Quiet r f g) : f = g := by
  funext i
  obtain ⟨J,hJ⟩ := hf i
  obtain ⟨K,hK⟩ := hg i
  exact hK.rigid hr hJ (he i)

/-- Even absolute continuity in just one direction forces zero
additive change. G may already include a change of coordinates or
congruence. T and G need not be independent. -/
theorem stationary (hr : ρ ≪ volume)
    (hf : ∀ᵐ z ∂μ, Good p (F z)) (hg : ∀ᵐ z ∂μ, Good p (G z))
    (ht : Measure.QuasiMeasurePreserving T μ μ)
    (he : ∀ᵐ z ∂μ, Quiet r (F (T z)) (G z)) :
    ∀ᵐ z ∂μ, F (T z) = G z := by
  filter_upwards [ht.ae hf,hg,he] with z h1 h2 h3
  exact separated hr h1 h2 h3

theorem singular (hr : ρ ≪ volume)
    (hf : ∀ᵐ z ∂μ, Good p (F z)) (hg : ∀ᵐ z ∂μ, Good p (G z))
    (ht : Measurable T) (he : ∀ᵐ z ∂μ, Quiet r (F (T z)) (G z))
    (hn : ∀ᵐ z ∂μ, F (T z) ≠ G z) :
    μ ⟂ₘ μ.map T := by
  let S : Set Ω := {z | ¬ Good p (F z)}
  refine ⟨toMeasurable μ S,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measure_toMeasurable]
    exact ae_iff.mp hf
  rw [Measure.map_apply ht (measurableSet_toMeasurable _ _).compl]
  apply measure_mono_null (t:= {z | ¬ (T z ∈ toMeasurable μ S)}) (by exact fun _ h => h)
  apply ae_iff.mp
  filter_upwards [hg,he,hn] with z h1 h2 h3
  exact subset_toMeasurable μ S (show ¬ Good p (F (T z)) from
    fun h => h3 (separated hr h h1 h2))

/-- For a unitary carrying the position PVM, apply Born covariance
to the constant state. Its image supplies this vector x. -/
theorem born (ht : Measurable T) (x : Lp ℂ 2 μ)
    (hx : ∀ S : Set Ω, MeasurableSet S →
      μ (T ⁻¹' S) = ENNReal.ofReal (∫ z in S, ‖x z‖^2 ∂μ)) :
    Measure.QuasiMeasurePreserving T μ μ := by
  refine ⟨ht,Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hs hz
  rw [Measure.map_apply ht hs,hx _ hs,setIntegral_measure_zero _ hz,ENNReal.ofReal_zero]

theorem continuous_paths (hr : ρ ≪ volume)
    {U : ℝ → Ω → Ω} {H : ℝ → Ω → ι → V → ℝ}
    (hf : ∀ᵐ z ∂μ, Good p (F z))
    (hg : ∀ t, ∀ᵐ z ∂μ, Good p (H t z))
    (ht : ∀ t, Measure.QuasiMeasurePreserving (U t) μ μ)
    (he : ∀ t, ∀ᵐ z ∂μ, Quiet r (F (U t z)) (H t z))
    (hc : ∀ᵐ z ∂μ, Continuous (fun t => F (U t z)) ∧ Continuous (fun t => H t z)) :
    ∀ᵐ z ∂μ, ∀ t, F (U t z) = H t z := by
  have hq (t : ℚ) : ∀ᵐ z ∂μ, F (U t z) = H t z := stationary hr hf (hg t) (ht t) (he t)
  filter_upwards [ae_all_iff.mpr hq,hc] with z hz h
  have hp := Rat.denseRange_cast.equalizer h.1 h.2 (funext hz)
  exact fun t => congrFun hp t

#print axioms separated
#print axioms stationary
#print axioms singular
#print axioms born
#print axioms continuous_paths
end Tail
end ADM.MovingGauge.Horizontal
