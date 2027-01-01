import ModularTime.AreaPhaseFiber
import Mathlib.Analysis.Convex.Integral

/-! The tested phase cost persists after arbitrary mixing. The limiting
law may have atoms or a continuous part, with different energies in each sector. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 1100000

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  {μ : Measure ι} [IsProbabilityMeasure μ] {f : ι → ℝ}

theorem arc_integrable (hm : Measurable f) (h : ∀ i, 0 ≤ f i) :
    Integrable (fun i => arcsin (f i)) μ := by
  apply Integrable.of_bound (measurable_arcsin.comp hm).aestronglyMeasurable (π/2)
  filter_upwards with i
  rw [Function.comp_apply,norm_eq_abs,abs_of_nonneg (arcsin_nonneg.mpr (h i))]
  exact arcsin_le_pi_div_two _

theorem mean_arc_mem (hm : Measurable f) (h : ∀ i, 0 ≤ f i) :
    (∫ i, arcsin (f i) ∂μ) ∈ Icc 0 (π/2) := by
  refine ⟨integral_nonneg (fun i => arcsin_nonneg.mpr (h i)),?_⟩
  simpa using integral_mono (arc_integrable (μ:=μ) hm h) (integrable_const (π/2))
    (fun _ => arcsin_le_pi_div_two _)

theorem arc_jensen (hm : Measurable f) (h : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    arcsin (∫ i, f i ∂μ) ≤ ∫ i, arcsin (f i) ∂μ := by
  have h0 (i) := (h i).1
  have he : sin ∘ (fun i => arcsin (f i)) = f := funext fun i =>
    sin_arcsin (by linarith [h0 i]) (h i).2
  have hi : Integrable f μ := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with i
    rw [norm_eq_abs,abs_of_nonneg (h0 i)]
    exact (h i).2
  have hs := strictConcaveOn_sin_Icc.concaveOn.le_map_integral continuous_sin.continuousOn
    isClosed_Icc (f:=fun i => arcsin (f i)) (μ:=μ)
    (Filter.Eventually.of_forall fun i => ⟨arcsin_nonneg.mpr (h0 i),
      (arcsin_le_pi_div_two _).trans (by linarith [pi_pos])⟩)
    (arc_integrable hm h0) (he.symm ▸ hi)
  have hh : (∫ i, f i ∂μ) ≤ sin (∫ i, arcsin (f i) ∂μ) := by
    exact (show (∫ i, f i ∂μ) = ∫ i, sin (arcsin (f i)) ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall (fun i => (congrFun he i).symm))).trans_le hs
  have ht := mean_arc_mem (μ:=μ) hm h0
  simpa only [arcsin_sin (show -(π/2) ≤ ∫ i, arcsin (f i) ∂μ by linarith [ht.1,pi_pos])
    ht.2] using arcsin_le_arcsin hh

variable {P : ι → Fiber α} {r e : ℝ}

theorem mean_angle (hb : Measurable (fun i => (P i).before))
    (ha : Measurable (fun i => (P i).after))
    (hi : Integrable (fun i => (P i).energy) μ)
    (hr : r ≤ ∫ i, (P i).before ∂μ) (he : (∫ i, (P i).energy ∂μ) ≤ e) :
    arcsin r - e/4 ≤ ∫ i, arcsin (P i).after ∂μ := by
  have h1 := arc_integrable (μ:=μ) hb fun i => (P i).before_mem.1
  have h2 := arc_integrable (μ:=μ) ha fun i => (P i).after_mem.1
  have hj := (arcsin_le_arcsin hr).trans (arc_jensen hb fun i => (P i).before_mem)
  have ht := integral_mono ((h1.sub h2).const_mul 4) hi (fun i => (P i).angular_cost)
  simp only [Pi.sub_apply] at ht
  rw [integral_const_mul,integral_sub h1 h2] at ht
  linarith only [ht,hj,he]

theorem perfect_price (hb : Measurable (fun i => (P i).before))
    (hi : Integrable (fun i => (P i).energy) μ) (hr : r ≤ ∫ i, (P i).before ∂μ)
    (hp : ∀ᵐ i ∂μ, (P i).after = 0) :
    4 * arcsin r ≤ ∫ i, (P i).energy ∂μ := by
  have hj := (arcsin_le_arcsin hr).trans (arc_jensen hb fun i => (P i).before_mem)
  have h1 := arc_integrable (μ:=μ) hb fun i => (P i).before_mem.1
  have hm := integral_mono_ae (h1.const_mul 4) hi
    (hp.mono fun i h => (P i).perfect_cost h)
  rw [integral_const_mul] at hm
  linarith only [hm,hj]

end ModularTime.Gowdy.HistoryReader
