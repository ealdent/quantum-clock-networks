import GravConditionalDiagonal

/-! # Positive-width clock windows recover the coherent probabilities

This avoids treating a sharp time value of measure zero as a non-null
projection. Width is measured in τ, not the original variance T.
-/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


theorem response_lipschitz (r a b : ℝ) : |response r a - response r b| ≤ |a-b| := by
  have h : ∀ x y : ℝ, |x+y| ≤ (1+x^2)*(1+y^2) := by
    intro x y
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x+1/2),sq_nonneg (y+1/2),mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    · nlinarith [sq_nonneg (x-1/2),sq_nonneg (y-1/2),mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have he : response r a - response r b =
      (b-a)*((a-r)+(b-r))/((1+(a-r)^2)*(1+(b-r)^2)) := by
    unfold response
    field_simp
    ring
  have hp : 0 < (1+(a-r)^2)*(1+(b-r)^2) := by positivity
  rw [he,abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp,abs_sub_comm b a]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

def band (τ δ : ℝ) := Ioo (variance (τ-δ)) (variance (τ+δ))

theorem band_measurable (τ δ : ℝ) : MeasurableSet (band τ δ) := measurableSet_Ioo

theorem band_pos (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < μ.real (band τ δ) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply (HalfFock.Dilation.law_interval (Real.exp_pos _).le _).ne'
  apply Real.exp_lt_exp.mpr
  linarith

theorem band_close {τ δ t : ℝ} (h : t ∈ band τ δ) : |clock t - τ| < δ := by
  have hp (x : ℝ) : variance x ∈ Ioi 0 := Real.exp_pos _
  have ht : t ∈ Ioi 0 := lt_trans (hp (τ-δ)) h.1
  have ha := clock_strict (hp _) ht h.1
  have hb := clock_strict ht (hp _) h.2
  rw [clock_variance] at ha hb
  rw [abs_lt]
  constructor <;> linarith

def frequency (k r τ δ : ℝ) : ℝ :=
  ‖coherent r (selected (band_measurable τ δ) k)‖^2

theorem response_integrable (k r : ℝ) : Integrable (fun t => response r (k * clock t)) μ := by
  have hm : Measurable (fun t => response r (k * clock t)) :=
    (response_continuous r).measurable.comp ((measurable_const (a:=k)).mul clock_measurable)
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (response_positive _ _)]
  exact response_le _ _

theorem frequency_bound (k r τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |frequency k r τ δ - response r (k*τ)| ≤ |k| * δ := by
  have hp := band_pos τ hδ
  have h := norm_setIntegral_le_of_norm_le_const (μ:=μ)
    (f:=fun t => response r (k * clock t) - response r (k*τ)) (C:=|k| * δ)
    (measure_lt_top μ (band τ δ)) (fun t ht => by
      rw [Real.norm_eq_abs]
      apply (response_lipschitz _ _ _).trans
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (band_close ht).le (abs_nonneg _))
  rw [integral_sub (response_integrable k r).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,Real.norm_eq_abs] at h
  rw [frequency,selected_probability,div_sub' hp.ne',abs_div,abs_of_pos hp,
    div_le_iff₀ hp]
  exact h

theorem frequency_limit (k r τ : ℝ) :
    Tendsto (frequency k r τ) (𝓝[>] 0) (𝓝 (response r (k*τ))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (fun δ : ℝ => |k| * δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => |k| * δ) := by fun_prop
    simpa only [mul_zero] using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.dist_eq]
  exact frequency_bound k r τ hδ

theorem finite_separation {k l τ σ : ℝ} (h : k*τ ≠ l*σ) :
    ∃ r : ℝ, (r = 0 ∨ r = 1) ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      frequency k r τ δ ≠ frequency l r σ δ := by
  have he : ∃ r : ℝ, (r = 0 ∨ r = 1) ∧ response r (k*τ) ≠ response r (l*σ) := by
    by_cases e : response 0 (k*τ) = response 0 (l*σ)
    · exact ⟨1,Or.inr rfl,fun g => h (separate zero_ne_one e g)⟩
    exact ⟨0,Or.inl rfl,e⟩
  obtain ⟨r,hr,hn⟩ := he
  refine ⟨r,hr,?_⟩
  have hlim := (frequency_limit k r τ).sub (frequency_limit l r σ)
  exact (hlim.eventually (eventually_ne_nhds (sub_ne_zero.mpr hn))).mono
    fun _ he => sub_ne_zero.mp he

#print axioms band_pos
#print axioms frequency_bound
#print axioms frequency_limit
#print axioms finite_separation
end ADM.Quantum.GravJoint.Conditional
