import GravConditionalClosure

/-! # Normalized approximate solutions escape every bounded clock interval -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Rate (tail logEvent logEvent_norm_sq)

def interval (a b : ℝ) : Space →L[ℂ] Space :=
  logEvent (measurableSet_Ioc (a:=a) (b:=b))

theorem interval_norm (v : Space) {a b : ℝ} (hab : a ≤ b) :
    ‖interval a b v‖^2 = tail v a - tail v b := by
  have hi : Integrable (fun t => ‖v t‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  rw [interval,tail,tail,logEvent_norm_sq,logEvent_norm_sq,logEvent_norm_sq,
    ← integral_sub (hi.indicator (measurableSet_Ioi.preimage Real.measurable_log))
      (hi.indicator (measurableSet_Ioi.preimage Real.measurable_log))]
  apply integral_congr_ae
  filter_upwards with t
  rcases lt_or_ge a (Real.log t) with h|h
  · rcases lt_or_ge b (Real.log t) with g|g
    · simp [h,g,not_le.mpr g]
    simp [h,g,not_lt.mpr g]
  simp [not_lt.mpr h,not_lt.mpr (h.trans hab)]

theorem interval_compl (v : Space) (a b : ℝ) :
    ‖v - interval a b v‖^2 = ‖v‖^2 - ‖interval a b v‖^2 := by
  have hi : Integrable (fun t => ‖v t‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  rw [Rate.norm_sq,Rate.norm_sq,interval,logEvent_norm_sq,
    ← integral_sub hi (hi.indicator (measurableSet_Ioc.preimage Real.measurable_log))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v (interval a b v),
    Rate.logEvent_ae (measurableSet_Ioc (a:=a) (b:=b)) v] with t e k
  unfold interval at e
  rw [e,Pi.sub_apply,k]
  by_cases h : Real.log t ∈ Ioc a b <;> simp [h]

theorem interval_exhaust (v : Space) :
    Tendsto (fun t : ℝ => ‖v - interval (-t) t v‖) atTop (𝓝 0) := by
  have h₁ := (Rate.tail_atBot v).comp tendsto_neg_atTop_atBot
  have h₂ := (tendsto_const_nhds (x:=‖v‖^2)).sub (h₁.sub (Rate.tail_atTop v))
  have h : Tendsto (fun t : ℝ => ‖v - interval (-t) t v‖^2) atTop (𝓝 0) := by
    rw [sub_zero,sub_self] at h₂
    apply h₂.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [interval_compl,interval_norm v (neg_le_self ht)]
    rfl
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

variable (u : Interaction) (r : Stationary.Critical u) {v d : Space}

theorem interval_bound (h : (v,d) ∈ closure (sums u r)) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ‖interval a b v‖^2 ≤ ‖v‖ * ‖d - (c:ℂ) • v‖ * ((b-a)/(3/2)) := by
  have e := tail_bound u r h (b/(3/2)) (a/(3/2)) c
  rw [mul_div_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0),abs_sub_comm (a/(3/2)),
    ← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num))] at e
  rw [interval_norm v hab]
  exact (le_abs_self _).trans e

#print axioms interval_norm
#print axioms interval_compl
#print axioms interval_exhaust
#print axioms interval_bound
end ADM.Quantum.GravJoint.Conditional
