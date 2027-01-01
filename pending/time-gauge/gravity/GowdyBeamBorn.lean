import GowdyBeamMean

/-! # Concentration of the full self-adjoint physical metric measurement -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (low high gamma effective J)
open Operator.Spectrum
variable {A a b : ℝ}

theorem initial_unit (A h : ℝ) : ‖initial A h‖ = 1 := prepared_unit _ _

theorem residual_transfer (ha : 0 < A) {B : Prescription} (hb : Controlled B)
    {m : ℝ} (hm : Tendsto (ideal B A) small (𝓝 m)) :
    Tendsto (fun h : ℝ => (h:ℂ) • action B A h - (m:ℂ) • initial A h) small (𝓝 0) := by
  have he : Tendsto (fun h : ℝ => (ideal B A h : ℂ) • initial A h -
      (m:ℂ) • initial A h) small (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← sub_smul,norm_smul,initial_unit,mul_one,← Complex.ofReal_sub,Complex.norm_real]
    simpa using (hm.sub_const m).norm
  simpa only [sub_add_sub_cancel,add_zero] using (residual ha hb).add he

theorem classical_limit (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    Tendsto (fun h : ℝ => (h:ℂ) • action (accumulated zero_lt_one ha hb) A h -
      (change (effective A) a b:ℂ) • initial A h) small (𝓝 0) :=
  residual_transfer hA (accumulated_control ha hb) (ideal_limit A ha hb)

def law (ha : 0 < a) (hb : 0 < b) (A h : ℝ) : Measure ℝ :=
  measurement zero_lt_one ha hb (initial A h)

theorem probability (ha : 0 < a) (hb : 0 < b) (A h : ℝ) :
    IsProbabilityMeasure (law ha hb A h) :=
  measurement_probability zero_lt_one ha hb (initial_unit A h)

def risk (μ : Measure ℝ) (h m : ℝ) := ∫ z : ℝ, (h*z-m)^2 ∂μ

theorem scaled_moment {x y : fixed} {μ : Measure ℝ}
    (he : ∀ r : ℝ, Integrable (fun z : ℝ => (z-r)^2) μ ∧
      (∫ z : ℝ, (z-r)^2 ∂μ) = ‖y-(r:ℂ) • x‖^2)
    {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun z : ℝ => (h*z-m)^2) μ ∧
    risk μ h m = ‖(h:ℂ) • y - (m:ℂ) • x‖^2 := by
  have hf : (fun z => (h*z-m)^2) = fun z => h^2*(z-m/h)^2 := by
    funext z
    rw [← mul_pow,mul_sub,mul_div_cancel₀ _ hh.ne']
  have hg : (h:ℂ) • y - (m:ℂ) • x = (h:ℂ) • (y - ((m/h:ℝ):ℂ) • x) := by
    rw [smul_sub,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
  unfold risk
  rw [hf,hg,integral_const_mul,(he _).2,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  exact ⟨(he _).1.const_mul _,rfl⟩

theorem moment (ha : 0 < a) (hb : 0 < b) (A : ℝ) {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun z => (h*z-m)^2) (law ha hb A h) ∧
    risk (law ha hb A h) h m =
      ‖(h:ℂ) • action (accumulated zero_lt_one ha hb) A h - (m:ℂ) • initial A h‖^2 :=
  scaled_moment (measurement_moments zero_lt_one ha hb (action_graph _ _ _)).2.2 hh m

theorem moving_metric (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    Tendsto (fun h => risk (law ha hb A h) h (change (gamma A (idx h)) a b)) small (𝓝 0) := by
  have h := (residual hA (accumulated_control ha hb)).norm.pow 2
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [h_pos] with h hh
  rw [(moment ha hb A hh _).2,← ideal_vacuum A hh ha hb]

theorem limiting_metric (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    Tendsto (fun h => risk (law ha hb A h) h (change (effective A) a b)) small (𝓝 0) := by
  have h := (classical_limit ha hb hA).norm.pow 2
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact h.congr' (h_pos.mono (fun _ hh => (moment ha hb A hh _).2.symm))

#print axioms probability
#print axioms moving_metric
#print axioms limiting_metric

end ADM.Gowdy.Beam
