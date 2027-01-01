import GravConditionalEnergy
import GravConditionalProbe

/-! # A normalized state realizing conditional gravitational evolution -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


/-- The effective clock is defined almost everywhere in the variance law.
Values outside the positive half-line play no role. -/
def clock (t : ℝ) : ℝ := Real.log t / (3/2)

def variance (τ : ℝ) := Real.exp ((3/2)*τ)

theorem clock_variance (τ : ℝ) : clock (variance τ) = τ := by
  rw [clock,variance,Real.log_exp,mul_div_cancel_left₀ _ (by norm_num : (3/2:ℝ) ≠ 0)]

theorem variance_clock {t : ℝ} (ht : 0 < t) : variance (clock t) = t := by
  rw [variance,clock,mul_div_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0),Real.exp_log ht]

theorem clock_measurable : Measurable clock := Real.measurable_log.div_const _

theorem clock_strict : StrictMonoOn clock (Ioi 0) := by
  intro t ht u hu h
  exact div_lt_div_of_pos_right (Real.strictMonoOn_log ht hu h) (by norm_num)

theorem clock_continuous {t : ℝ} (ht : 0 < t) : ContinuousAt clock t :=
  (Real.continuousAt_log ht.ne').div_const _

theorem clock_scale (s : ℝ) {t : ℝ} (ht : 0 < t) :
    clock (Real.exp ((3/2)*s) * t) = s + clock t := by
  rw [clock,clock,Real.log_mul (Real.exp_pos _).ne' ht.ne',Real.log_exp]
  ring

private theorem prepare_mem (k : ℝ) : MemLp (fun t => ray (k * clock t)) 2 μ := by
  have hm := ray_continuous.stronglyMeasurable.comp_measurable ((measurable_const (a:=k)).mul clock_measurable)
  refine (memLp_const (μ:=μ) (p:=2) (1:ℝ)).congr_norm hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simp [ray_norm]

def state (k : ℝ) : Space := (prepare_mem k).toLp _

theorem state_ae (k : ℝ) : ⇑(state k) =ᵐ[μ] fun t => ray (k * clock t) :=
  (prepare_mem k).coeFn_toLp

theorem state_eval (k : ℝ) :
    ∀ᵐ t ∂μ, ∀ᵐ z ∂μ, state k t z = Complex.exp (-Complex.I * (k * clock t:ℝ) * z) := by
  filter_upwards [state_ae k] with t h
  rw [h]
  exact ray_ae _

theorem state_normalized (k : ℝ) : ‖state k‖ = 1 := by
  refine Eq.trans ?_ J_unit
  apply Rate.norm_eq_of_norm
  filter_upwards [state_ae k,J_ae 1] with t h e
  rw [h,ray_norm,e,map_one]
  simpa only [ray,rotate_zero] using (ray_norm 0).symm

theorem state_zero : state 0 = J 1 := by
  apply Lp.ext
  filter_upwards [state_ae 0,J_ae 1] with t h e
  rw [h,e,zero_mul,ray,rotate_zero,map_one (slice t)]

/-- The conditional ray at log-variance time τ, quadratic Born law,
and strong Schrödinger derivative come from the same representative. -/
theorem conditional (k : ℝ) :
    ∀ᵐ t ∂μ, ‖state k t‖ = 1 ∧
      (∀ r, ‖reference r (state k t)‖^2 = response r (k * clock t)) ∧
      ∃ w, Energy k (state k t) w ∧
        HasDerivAt (fun τ => ray (k*τ)) ((-Complex.I) • w) (clock t) := by
  filter_upwards [state_ae k] with t h
  rw [h]
  exact ⟨ray_norm _,fun r => born r _,ray_schrodinger _ _⟩

/-- Exact relation to the physical dilation group. The change-of-measure
amplitude remains and prevents stationarity of this joint vector. -/
theorem dilation (k s : ℝ) :
    ⇑(Rate.evolve s (state k)) =ᵐ[μ] fun t =>
      (HalfFock.Dilation.factor ((3/2)*s) t:ℂ) • rotate (k*s) (state k t) := by
  filter_upwards [Rate.scale_ae ((3/2)*s) (state k),state_ae k,
    Rate.scaled_ae ((3/2)*s) (state_ae k),HalfFock.Dilation.law_pos] with t a b c d
  rw [Rate.evolve,a,b,c,clock_scale _ d,rotate_ray,mul_add]

#print axioms state_eval
#print axioms state_normalized
#print axioms state_zero
#print axioms conditional
#print axioms dilation
end ADM.Quantum.GravJoint.Conditional
