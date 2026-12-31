import MovingGaugeSmear

/-! # A two-level test requiring no moment bound on limiting coefficients -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A nonnegative integral tending to zero forces pointwise lower limit
zero almost everywhere, including for a nonmeasurable representative. -/
theorem fatou_zero {F : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (F n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] F n)
    (h : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, liminf (fun n => ENNReal.ofReal (F n z)) atTop = 0 := by
  have hm (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (F n z)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  let G n := (hm n).mk _
  have he : ∀ᵐ z ∂μ, ∀ n, ENNReal.ofReal (F n z) = G n z :=
    ae_all_iff.mpr fun n => (hm n).ae_eq_mk
  have hc : AEMeasurable (fun z => liminf (fun n => ENNReal.ofReal (F n z)) atTop) μ := by
    refine (Measurable.liminf (f:=G) (fun n => (hm n).measurable_mk)).aemeasurable.congr ?_
    filter_upwards [he] with z hz
    exact congrArg (fun v : ℕ → ENNReal => liminf v atTop) (funext fun n => (hz n).symm)
  apply (lintegral_eq_zero_iff' hc).mp
  refine le_antisymm ((lintegral_liminf_le' hm).trans ?_) bot_le
  simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)]
  simpa using (ENNReal.tendsto_ofReal h).liminf_eq.le

variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]

/-- A continuous nonnegative spatial response, nonzero somewhere,
forces a strictly positive lower bound at this single realization. -/
theorem fatou_strict {F : ℕ → X → ℝ} {f : X → ℝ}
    (hc : ∀ n, Continuous (F n)) (hp : ∀ n x, 0 ≤ F n x)
    (hf : Continuous f) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (he : ∃ x, 0 < f x) :
    0 < liminf (fun n => ENNReal.ofReal (∫ x, F n x ∂ν)) atTop := by
  have hi (n : ℕ) : Integrable (F n) ν :=
    (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp' : 0 ≤ f := fun x => ge_of_tendsto (ht x) (Eventually.of_forall fun n => hp n x)
  obtain ⟨x,hx⟩ := he
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ:=ν) hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp' hx.ne'
  apply (ENNReal.ofReal_pos.mpr hpos).trans_le
  rw [ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall hp')]
  simp_rw [fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))]
  refine le_trans ?_ (lintegral_liminf_le
    (f:=fun n x => ENNReal.ofReal (F n x)) fun n => (hc n).measurable.ennreal_ofReal)
  exact lintegral_mono fun x => (ENNReal.tendsto_ofReal (ht x)).liminf_eq.ge

#print axioms fatou_zero
#print axioms fatou_strict
end ADM.MovingGauge
