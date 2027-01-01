import ModularTime.AreaPhaseMean

/-! Below the natural vacuum resolution, varying the individual
preparations at fixed mean resources cannot lower the binary curve. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 900000

def binaryError (c : ℝ) := (1-cos (arcsin c))/2

def priceCurve (r e : ℝ) := (1-cos (max 0 (arcsin r - e/4)))/2

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  {μ : Measure ι} [IsProbabilityMeasure μ] {P : ι → Fiber α} {r e : ℝ}

theorem binary_curve (hb : Measurable (fun i => (P i).before))
    (ha : Measurable (fun i => (P i).after))
    (hi : Integrable (fun i => (P i).energy) μ)
    (hr : r ≤ ∫ i, (P i).before ∂μ) (he : (∫ i, (P i).energy ∂μ) ≤ e) :
    priceCurve r e ≤ ∫ i, binaryError (P i).after ∂μ := by
  let v := fun i => arcsin (P i).after
  have hm : Measurable v := measurable_arcsin.comp ha
  have ih : Integrable v μ := arc_integrable ha (fun i => (P i).after_mem.1)
  have ic : Integrable (cos ∘ v) μ := by
    apply Integrable.of_bound (continuous_cos.measurable.comp hm).aestronglyMeasurable 1
    filter_upwards with i
    rw [norm_eq_abs]
    exact abs_cos_le_one _
  have h0 (i) : v i ∈ Icc (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
  have h1 := strictConcaveOn_cos_Icc.concaveOn.le_map_integral
    continuous_cos.continuousOn isClosed_Icc (Filter.Eventually.of_forall h0) ih ic
  have h2 := mean_arc_mem (μ:=μ) ha fun i => (P i).after_mem.1
  have h3 := max_le h2.1 (mean_angle hb ha hi hr he)
  have h4 := h2.2.trans (show π/2 ≤ π by linarith [pi_pos])
  have h5 := h1.trans (antitoneOn_cos ⟨le_max_left _ _,h3.trans h4⟩ ⟨h2.1,h4⟩ h3)
  change (1-cos (max 0 (arcsin r-e/4)))/2 ≤ ∫ i, (1-(cos ∘ v) i)/2 ∂μ
  rw [integral_div,integral_sub (integrable_const _) ic,show (∫ _i : ι, (1:ℝ) ∂μ) = 1 by simp]
  exact div_le_div_of_nonneg_right (sub_le_sub_left h5 _) (by norm_num)

theorem exact_curve (he : e ∈ Icc (0:ℝ) (2*π)) :
    priceCurve 1 e = (1 - sin (e/4))/2 := by
  rw [priceCurve,arcsin_one,max_eq_right (by linarith [he.2] : 0 ≤ π/2-e/4),cos_pi_div_two_sub]

theorem price_nonzero (he : 0 ≤ e) :
    0 < priceCurve r e ↔ e < 4*arcsin r := by
  constructor
  · intro h
    by_contra! hn
    rw [priceCurve,max_eq_left (by linarith : arcsin r-e/4 ≤ 0),cos_zero] at h
    norm_num at h
  intro h
  have hp : 0 < arcsin r - e/4 := by linarith
  have hh : arcsin r - e/4 ≤ π := by linarith [arcsin_le_pi_div_two r,pi_pos]
  have ht := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hp.le,hh⟩ hp
  rw [cos_zero] at ht
  rw [priceCurve,max_eq_right hp.le]
  exact div_pos (sub_pos.mpr ht) (by norm_num)

end ModularTime.Gowdy.HistoryReader
