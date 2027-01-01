import ModularTime.AreaAllocImprove

/-! From the original root cost of a tag to stationarity almost surely.
Only a comparison with one explicit competitor is needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x t : Ω → ℝ} {a d : ℝ}

omit [IsProbabilityMeasure μ] in
theorem drop_zero {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : g ≤ᵐ[μ] f) (he : (∫ w, f w ∂μ) ≤ ∫ w, g w ∂μ) : f =ᵐ[μ] g := by
  have hn : 0 ≤ᵐ[μ] f-g := h.mono fun w hw => sub_nonneg.mpr hw
  have hz : ∫ w, (f-g) w ∂μ = 0 := by
    simp only [Pi.sub_apply,integral_sub hf hg,le_antisymm he (integral_mono_ae hg hf h),
      sub_self]
  have ht := (integral_eq_zero_iff_of_nonneg_ae hn (hf.sub hg)).mp hz
  exact ht.mono fun w hw => sub_eq_zero.mp hw

theorem cos_int (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x) :
    Integrable (fun w => cos (x w)) μ := by
  apply Integrable.of_bound (measurable_cos.comp hx).aestronglyMeasurable 1
  filter_upwards with w using (norm_eq_abs _).le.trans (abs_cos_le_one (x w))

theorem toll_mean (hx : Measurable x) (ht : Integrable (fun w => t w^2) μ) (k : ℝ) :
    Integrable (fun w => toll k (x w) (t w)) μ ∧
    (∫ w, toll k (x w) (t w) ∂μ) =
      (∫ w, t w^2 ∂μ)/2+k*(1-∫ w, cos (x w) ∂μ) := by
  have hi : Integrable (fun w => 1-cos (x w)) μ := (integrable_const (1:ℝ)).sub (cos_int μ hx)
  refine ⟨(ht.div_const _).add (hi.const_mul _),?_⟩
  unfold toll
  rw [integral_add (ht.div_const _) (hi.const_mul _),
    integral_div,integral_const_mul,integral_sub (integrable_const _) (cos_int μ hx)]
  simp [measureReal_def]

theorem root_to_sq (hd : 0 < d) {u v w : ℝ}
    (hw : 0 ≤ w) (h : a*v-√w ≤ a*u-d) :
    d^2/2+a*d*(1-u) ≤ w/2+a*d*(1-v) := by
  linarith only [mul_le_mul_of_nonneg_left h hd.le,sq_nonneg (√w-d),sq_sqrt hw]

end ModularTime.Gowdy.HistoryReader.Allocation
