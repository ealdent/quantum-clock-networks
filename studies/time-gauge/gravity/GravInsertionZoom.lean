import GravInsertionDerivative

/-! # Bounded probes at progressively smaller variance -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480
open HalfFock (d B)
open HalfFock.Variance (poly)
open HalfFock.Moments (probeAt poly_probe pairings pairings_ne)
open HalfFock.Insertion (jetRow jet_identity jet_zero)
open TorusSpace
open HalfFock.Dilation (factor)

/-- A fixed continuous window, controlling a variance power of order 2m. -/
def window (m : ℕ) : Mask where
  f t := (weight X t)^(2*m)
  cont := (weight_cont _).pow _
  bound t := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((suppress X).bound _)

theorem window_bound (m : ℕ) (t : ℝ) :
    ‖(window m).f t‖ * ‖(t:ℂ)‖^(2*m) ≤ 1 := by
  have h := (attenuate X).bound t
  simp only [attenuate,reading,eval_X,norm_mul] at h
  rw [window,norm_pow,← mul_pow]
  exact pow_le_one₀ (by positivity) h

/-- Dilation to b² times the variance, followed by the fixed window.
The prefactor keeps a nonzero near-zero m-th power response visible. -/
def zoom (m : ℕ) (b : ℝ) : Space →L[ℂ] Space :=
  (((b:ℂ)^(2*m+1))⁻¹) • ((window m).act.comp
    (Rate.scale (2*Real.log b)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem zoom_ae (m : ℕ) (b : ℝ) (v : Space) :
    ∀ᵐ t ∂μ, zoom m b v t = ((b:ℂ)^(2*m+1))⁻¹ •
      ((window m).f t • Rate.scale (2*Real.log b) v t) := by
  let x := Rate.scale (2*Real.log b) v
  filter_upwards [Lp.coeFn_smul (((b:ℂ)^(2*m+1))⁻¹) ((window m).act x),
      (window m).ae_act x] with t e a
  change ((((b:ℂ)^(2*m+1))⁻¹) • (window m).act x : Space) t = _
  rw [e,Pi.smul_apply,a]

theorem exp_scale {b : ℝ} (hb : 0 < b) :
    Real.exp (2*Real.log b) = b^2 := by
  rw [two_mul,Real.exp_add,Real.exp_log hb,sq]

private theorem small_power {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 0 < m) :
    (b^(2*m+1))⁻¹ * (b^2)^(2*m) = b^(2*m-1) := by
  rw [← pow_mul,show 2*(2*m) = 2*m+1+(2*m-1) by omega,pow_add b (2*m+1),
    inv_mul_cancel_left₀ (pow_ne_zero _ hb.ne')]

theorem zoom_norm {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 0 < m)
    {x y : Space} (h : ∀ᵐ t ∂μ, x t = (weight X t ^ m * (t:ℂ)^(2*m)) • y t) :
    ‖zoom m b x‖ ≤ b^(2*m-1) * ‖y‖ := by
  let s := 2*Real.log b
  rw [← (Rate.scale s).norm_map y]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [zoom_ae m b x,Rate.scale_ae s x,Rate.scale_ae s y,Rate.scaled_ae s h]
      with t e a c g
  rw [e,a,g,c,show Real.exp s = b^2 from exp_scale hb,Complex.ofReal_mul,mul_pow]
  simp only [norm_smul,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb]
  have hw : ‖weight X (b^2*t)‖^m ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((suppress X).bound _)
  have hx : ‖(window m).f t‖ * |t|^(2*m) ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using window_bound m t
  calc
    _ = ((b^(2*m+1))⁻¹ * (b^2)^(2*m)) *
          ((‖(window m).f t‖ * |t|^(2*m)) * ‖weight X (b^2*t)‖^m) *
          (|factor s t| * ‖y (b^2*t)‖) := by ring
    _ ≤ _ := by
      rw [small_power hb hm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity)
          (mul_le_one₀ hx (by positivity) hw)) (by positivity)

#print axioms zoom_ae
#print axioms zoom_norm
end ADM.Quantum.GravJoint.Local
