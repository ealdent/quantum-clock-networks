import ModularTime.AreaVacuumPrecision

/-! The optimal allowance is spent exactly, with value equal to a
single weighted score test. A separate constant test suffices when
the location law can be chosen as well. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open MeasureTheory Set Real
set_option maxHeartbeats 1250000
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {J a : α → ℝ} {m M B z R D : ℝ}

def price (μ : Measure α) (J b : α → ℝ) := ∫ x, 1/(J x+b x) ∂μ

theorem optimal_allocation (μ : Measure α) [IsProbabilityMeasure μ]
    (hj : Measurable J) (hl : ∀ x, m ≤ J x) (hu : ∀ x, J x ≤ M)
    (hm : 0 < m) (hm' : m ≤ M) (hb : 0 ≤ B) :
    ∃ z ≥ m, (∀ x, 0 ≤ fill J z x) ∧ Integrable (fill J z) μ ∧
      (∫ x, fill J z x ∂μ) = 4*B ∧
      price μ J (fill J z) =
        (∫ x, 2*weight J z x-J x*weight J z x^2 ∂μ)-4*B/z^2 ∧
      ∀ b, (∀ x, 0 ≤ b x) → Integrable b μ → (∫ x, b x ∂μ) ≤ 4*B →
         price μ J (fill J z) ≤ price μ J b := by
  obtain ⟨z,hz,hf⟩ := allocation (μ:=μ) hj hl hu hm' hb
  have hp := hm.trans_le hz.1
  have h1 : price μ J (fill J z) = ∫ x, weight J z x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [fill,weight]
    rcases le_total z (J x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h,add_zero]
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h,add_sub_cancel]
  refine ⟨z,hz.1,fun _ => le_max_right _ _,fill_int hj hl z,hf,?_,?_⟩
  · rw [h1,precision_dual hj hl hp hf]
  · intro b h0 hi hc
    rw [h1]
    exact optimal hj hl hm hp hf h0 hi hc

def totalInfo (D m : ℝ) := 4*D+(rate-4*metric)*m

theorem free_precision (hm : 0 < m) (hl : ∀ x, m ≤ a x) (hi : Integrable a μ)
    (he : D = B+metric*(∫ x, a x ∂μ)) (hb : 0 ≤ B)
    (hr : ∀ t : ℝ, 0 ≤ t →
      (∫ x, 2*t-(rate*a x)*t^2 ∂μ) - 4*B*t^2 ≤ R) :
    1/totalInfo D m ≤ R := by
  have h0 : m ≤ ∫ x, a x ∂μ := by
    simpa [Measure.real] using
      integral_mono (integrable_const m) hi (show (fun _ => m) ≤ a from hl)
  have h1 := metric_comparison.1
  have h2 : rate < 4*metric := metric_comparison.2
  have h3 : rate*(∫ x, a x ∂μ)+4*B ≤ totalInfo D m := by
    rw [totalInfo,he]
    linarith only [mul_le_mul_of_nonneg_right h2.le (sub_nonneg.mpr h0)]
  have hp : 0 < totalInfo D m :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos h1 (hm.trans_le h0))
      (by positivity)) h3
  let t := 1/totalInfo D m
  have ht := hr t (by unfold t; positivity)
  rw [integral_sub (integrable_const _) ((hi.const_mul _).mul_const _),
    integral_const,integral_mul_const,integral_const_mul] at ht
  simp [Measure.real] at ht
  have hw : 2*t-totalInfo D m*t^2=t := by unfold t;field_simp;ring
  change t ≤ R
  linarith only [hw,ht,mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]

end ModularTime.Gowdy.VacuumReadout
