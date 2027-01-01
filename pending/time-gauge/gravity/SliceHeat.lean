import SliceHeatIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Gaussian smoothing gives entire vectors without a spectral hypothesis -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter MeasureTheory Pair
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E} {σ : ℝ}

/-- The derivative of the shifted complex Gaussian with respect to z. -/
def heatSlope (σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (-2 * Complex.I / (σ:ℂ)^2) * ((t:ℂ) + Complex.I*z) *
    Complex.exp (-((((t:ℂ) + Complex.I*z)/(σ:ℂ))^2))

private theorem heat_scalar_diff (σ : ℝ) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (-((((t:ℂ) + Complex.I*w)/(σ:ℂ))^2)))
      (heatSlope σ z t) z := by
  have hd := (((hasDerivAt_id' z).const_mul Complex.I).const_add (t:ℂ)).div_const (σ:ℂ)
  apply ((hd.fun_pow 2).neg.cexp).congr_deriv
  simp only [heatSlope,Pi.neg_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
  ring

private def heatMajor (σ M t : ℝ) : ℝ :=
  ‖-2 * Complex.I / (σ:ℂ)^2‖ * (Real.exp (M^2/σ^2) *
    (|t| * Real.exp (-(1 / (2*σ^2)) * t^2) + M * Real.exp (-(1 / (2*σ^2)) * t^2)))

private theorem heatMajor_integrable (hσ : 0 < σ) (M : ℝ) : Integrable (heatMajor σ M) volume := by
  have ha : 0 < 1 / (2*σ^2) := by positivity
  have hi : Integrable (fun t : ℝ => |t| * Real.exp (-(1 / (2*σ^2)) * t^2)) volume := by
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using (integrable_mul_exp_neg_mul_sq ha).abs
  exact ((hi.add ((integrable_exp_neg_mul_sq ha).const_mul M)).const_mul
    (Real.exp (M^2/σ^2))).const_mul _

private theorem heatSlope_le (hσ : 0 < σ) {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (t : ℝ) :
    ‖heatSlope σ z t‖ ≤ heatMajor σ M t := by
  have hl : ‖(t:ℂ) + Complex.I*z‖ ≤ |t| + M := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
    exact add_le_add le_rfl hz
  rw [heatSlope,norm_mul,norm_mul]
  have hm : 0 ≤ M := (norm_nonneg z).trans hz
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
    (heat_scalar_le hσ hz t) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold heatMajor
  ring

/-- The differentiated kernel has only a linear factor in the integration
variable, so the entire continuation also holds for nondifferentiable x. -/
theorem heat_hasDerivAt (hu : GroupLaw U) (x : E) (hσ : 0 < σ) (z : ℂ) :
    HasDerivAt (heat U x σ) (∫ t : ℝ, heatSlope σ z t • U t x) z := by
  have hc : Continuous (fun t : ℝ => heatSlope σ z t • U t x) :=
    Continuous.smul (by unfold heatSlope; fun_prop) (hu.avg_orbit_cont x)
  have hb : ∀ᵐ t : ℝ ∂volume, ∀ w ∈ Metric.ball z 1,
      ‖heatSlope σ w t • U t x‖ ≤ heatMajor σ (‖z‖+1) t * ‖x‖ := by
    refine Eventually.of_forall fun t w hw => ?_
    rw [norm_smul,hu.avg_orbit_norm]
    exact mul_le_mul_of_nonneg_right (heatSlope_le hσ (norm_lt_of_mem_ball hw).le t) (norm_nonneg x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => Complex.exp (-((((t:ℂ) + Complex.I*w)/(σ:ℂ))^2)) • U t x)
    (F' := fun w t => heatSlope σ w t • U t x)
    (bound := fun t => heatMajor σ (‖z‖+1) t * ‖x‖)
    (μ := (volume : Measure ℝ)) (x₀ := z) (ε := 1) one_pos
    (Eventually.of_forall fun w => (hu.heat_integrable x hσ w).aestronglyMeasurable)
    (hu.heat_integrable x hσ z) hc.aestronglyMeasurable hb
    ((heatMajor_integrable hσ _).mul_const ‖x‖)
    (Eventually.of_forall fun t w _ => (heat_scalar_diff σ t w).smul_const (U t x))).2

theorem heat_diff (hu : GroupLaw U) (x : E) (hσ : 0 < σ) :
    Differentiable ℂ (heat U x σ) :=
  fun z => (hu.heat_hasDerivAt x hσ z).differentiableAt

#print axioms heat_hasDerivAt
#print axioms heat_diff
end ADM.Slice.GroupLaw
