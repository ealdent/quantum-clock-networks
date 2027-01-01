import ModularTime.AreaClipMesh

/-! The displacement may depend on the frequency. No regularity of
the joint law beyond measurability is needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ} {c p R L : ℝ}

def toll (p : ℝ) (x y : Ω → ℝ) (a : Ω) : ℝ := chord p (x a-y a) ^ 2

theorem int_toll (hp : 0 < p) (hx : Measurable x) (hy : Measurable y) :
    Integrable (toll p x y) μ := by
  refine Integrable.of_bound (by unfold toll chord; fun_prop)
    ((2*p)^2) (Eventually.of_forall fun a => ?_)
  unfold toll
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)) _

theorem charged (hp : 0 < p) (c : ℝ) {u v : ℝ} (hv : |v| ≤ c) :
    leftOver p c u ^ 2 ≤ chord p (u-v) ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (sampled hp hv u) _

theorem truncation (hp : 0 < p) (hc : 0 ≤ c) (hR : R ≤ 2*p)
    (hx : Measurable x) (hy : Measurable y) (hb : ∀ᵐ a ∂μ, |y a| ≤ c)
    (ht : ∫ a, toll p x y a ∂μ ≤ L) :
    (∫ a in {a | |x a| ≤ R}, excess c (x a) ^ 2 ∂μ) ≤ L+R^4/(2*p^2) := by
  let E := R^4/(2*p^2)
  have he : 0 ≤ E := by unfold E; positivity
  rw [← integral_indicator (measurableSet_le (show Measurable (fun a => |x a|) by fun_prop) measurable_const)]
  have hi := int_toll (μ := μ) hp hx hy
  apply le_trans (b := ∫ a, toll p x y a+E ∂μ)
  · apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun a => indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · exact hi.add (integrable_const _)
    filter_upwards [hb] with a ha
    change {a | |x a| ≤ R}.indicator _ a ≤ toll p x y a+E
    by_cases h : |x a| ≤ R
    · rw [indicator_of_mem (show a ∈ {a | |x a| ≤ R} from h)]
      exact (low hp hc hR h).trans (add_le_add_right (charged hp c ha) _)
    rw [indicator_of_notMem (show a ∉ {a | |x a| ≤ R} from h)]
    exact add_nonneg (sq_nonneg _) he
  rw [integral_add hi (integrable_const E), integral_const]
  simpa [E] using ht

theorem moment (hp : 0 < p) (hx : Measurable x) (hy : Measurable y)
    (ho : ∀ᵐ a ∂μ, |x a| ≤ π*p) (hb : ∀ᵐ a ∂μ, |y a| ≤ c)
    (ht : ∫ a, toll p x y a ∂μ ≤ L) :
    (∫ a, x a ^ 2 ∂μ) ≤ π^2/2*(c^2+L) := by
  have hi := int_toll (μ := μ) hp hx hy
  apply le_trans (b := ∫ a, π^2/2*(c^2+toll p x y a) ∂μ)
  · apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((integrable_const _).add hi).const_mul _)
    filter_upwards [ho,hb] with a ha hf using
      (second hp c ha).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (charged hp c hf) _) (by positivity))
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using ht

theorem tail (hp : 0 < p) (hr : 0 ≤ R) (hx : Measurable x) (hy : Measurable y)
    (ho : ∀ᵐ a ∂μ, |x a| ≤ π*p) (hb : ∀ᵐ a ∂μ, |y a| ≤ c)
    (ht : ∫ a, toll p x y a ∂μ ≤ L) :
    μ.real {a | R < |x a|} * R^2 ≤ π^2/2*(c^2+L) := by
  apply le_trans _ (moment hp hx hy ho hb ht)
  rw [← smul_eq_mul,← integral_indicator_const _ (measurableSet_lt measurable_const (show Measurable (fun a => |x a|) by fun_prop))]
  have hi : Integrable (fun a => x a ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) ((π*p)^2) ?_
    filter_upwards [ho] with a ha
    rw [Real.norm_eq_abs,← sq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall (fun a => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  apply Eventually.of_forall
  intro a
  change {a | R < |x a|}.indicator _ a ≤ x a ^ 2
  by_cases h : R < |x a|
  · rw [indicator_of_mem (show a ∈ {a | R < |x a|} from h),← sq_abs (x a)]
    exact pow_le_pow_left₀ hr h.le _
  rw [indicator_of_notMem (show a ∉ {a | R < |x a|} from h)]
  exact sq_nonneg _

end ModularTime.Gowdy.HistoryReader.Cutoff
