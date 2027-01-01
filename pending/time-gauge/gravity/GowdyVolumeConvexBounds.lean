import GowdyVolumeConvexFibre
import GowdyVolumeConvexClock

/-! # Lower bounds from a form estimate at a single time

A lower bound for C at time b transfers to the velocity there and,
by convexity, to every subsequent mean displacement. On a band with
radius R the reciprocal packet contributes a factor at least 1/R².
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}

open History VolumeFlow VolumeTrace MeasureTheory
open ArealFourier (fourier)
variable {R : ℝ} {x z : Kin E}
open VolumePhase (action μ)

/-- The static kinetic term is always a lower form bound. -/
theorem Split.kinetic_le (h : Split A T V) (b : ℝ) (u : E) :
    mean T u ≤ mean (A.C b) u := by
  rw [h.C,mean_add,mean_scale]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (h.V_pos u))

theorem μ_lower {D b : ℝ} (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) (v : E) (k : ℝ) :
    D * ‖v‖^2 / k^2 ≤ μ A v k b := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using hD (U A k 0 b v)

theorem packet_lower_bound {D b : ℝ} (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u)
    (a : ℝ) (x z : Kin E) :
    3/4 * ‖x‖^2 + D * ‖z‖^2 ≤ packetVelocity A a x z b := by
  rw [packetVelocity,direct_mean]
  refine add_le_add le_rfl ?_
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have he : ‖z‖^2 = ∫ k : ℝ, ‖z k‖^2 := by
    simpa only [ArealWindow.event_univ,setIntegral_univ] using
      ArealWindow.event_norm_sq MeasurableSet.univ z
  rw [he,← integral_const_mul]
  refine integral_mono (hi.const_mul D) (direct_mean_integrable A a b z _) fun k => ?_
  simpa only [LinearIsometryEquiv.norm_map] using hD (U A k a b (z k))

omit [CompleteSpace E] in
theorem band_norm (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) :
    ‖x‖ ≤ R * ‖z‖ := by
  rw [← Real.norm_of_nonneg hR,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hz,hx,Lp.coeFn_smul R z] with k h he hs
  rw [hs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hR]
  by_cases hk : k ∈ Icc (-R) R
  · rw [← h,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hk) (norm_nonneg _)
  rw [he hk,norm_zero]
  exact mul_nonneg hR (norm_nonneg _)

theorem Split.clock_lower_band (h : Split A T V) (a b : ℝ) (hR : 0 < R)
    (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x))
    {D : ℝ} (hd : 0 ≤ D) (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) :
    (3/4 + D/R^2) * ‖x‖^2 ≤ deriv (clock A a x) b := by
  rw [h.clock_rate a hR.le hz hx hb hf,add_mul]
  refine le_trans ?_ (packet_lower_bound hD a x z)
  have he := pow_le_pow_left₀ (norm_nonneg _) (band_norm hR.le hz hx) 2
  rw [mul_pow] at he
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < R^2)]
  exact (mul_le_mul_of_nonneg_left he hd).trans_eq (by ring)

theorem Split.clock_displacement (h : Split A T V) (a : ℝ) {b c : ℝ} (hbc : b < c)
    (hR : 0 < R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x))
    {D : ℝ} (hd : 0 ≤ D) (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) :
    (3/4 + D/R^2) * ‖x‖^2 * (c-b) ≤ clock A a x c - clock A a x b := by
  have hs := (h.clock_convex a hR.le hz hx hb hf).le_slope_of_hasDerivAt
    (mem_univ b) (mem_univ c) hbc (clock_derivative h.expansion a b hR.le hz hx hb hf)
  have hv := h.clock_lower_band a b hR hz hx hb hf hd hD
  rw [h.clock_rate a hR.le hz hx hb hf] at hv
  rw [slope_def_field] at hs
  exact (le_div_iff₀ (sub_pos.mpr hbc)).mp (hv.trans hs)

theorem Split.action_displacement (h : Split A T V) {b c : ℝ} (hbc : b < c)
    {D : ℝ} (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) (v : E) (k : ℝ) :
    D * ‖v‖^2 / k^2 * (c-b) ≤ action A v k c - action A v k b := by
  have hs := (h.action_convex v k).le_slope_of_hasDerivAt (mem_univ b) (mem_univ c) hbc
    (VolumePhase.action_deriv A v k b)
  rw [slope_def_field] at hs
  exact (le_div_iff₀ (sub_pos.mpr hbc)).mp ((μ_lower hD v k).trans hs)

theorem Split.strict_clock_displacement (h : Split A T V) (a : ℝ) {b c : ℝ} (hbc : b < c)
    (hR : 0 < R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x))
    (hsc : StrictConvexOn ℝ univ (clock A a x))
    {D : ℝ} (hd : 0 ≤ D) (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) :
    (3/4 + D/R^2) * ‖x‖^2 * (c-b) < clock A a x c - clock A a x b := by
  have hs := hsc.lt_slope_of_hasDerivAt (mem_univ b) (mem_univ c) hbc
    (clock_derivative h.expansion a b hR.le hz hx hb hf)
  have hv := h.clock_lower_band a b hR hz hx hb hf hd hD
  rw [h.clock_rate a hR.le hz hx hb hf] at hv
  rw [slope_def_field] at hs
  exact (lt_div_iff₀ (sub_pos.mpr hbc)).mp (hv.trans_lt hs)

theorem strict_action_displacement {b c k D : ℝ} {v : E} (hbc : b < c)
    (hsc : StrictConvexOn ℝ univ (action A v k)) (hD : ∀ u : E, D * ‖u‖^2 ≤ mean (A.C b) u) :
    D * ‖v‖^2 / k^2 * (c-b) < action A v k c - action A v k b := by
  have hs := hsc.lt_slope_of_hasDerivAt (mem_univ b) (mem_univ c) hbc
    (VolumePhase.action_deriv A v k b)
  rw [slope_def_field] at hs
  exact (lt_div_iff₀ (sub_pos.mpr hbc)).mp ((μ_lower hD v k).trans_lt hs)

#print axioms Split.strict_clock_displacement
#print axioms strict_action_displacement
#print axioms Split.kinetic_le
#print axioms μ_lower
#print axioms packet_lower_bound
#print axioms band_norm
#print axioms Split.clock_lower_band
#print axioms Split.clock_displacement
#print axioms Split.action_displacement

end ADM.Gowdy.VolumeConvex
