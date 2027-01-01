import GravInsertionZoom

/-! # Nonzero rescaled response of a corrected dilation at vanishing variance -/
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

theorem signal_evolved (s : ℝ) (m : ℕ) :
    ∀ᵐ t ∂μ, signal m (rows (evolved s)) t =
      (pairings m * (weight X t * ((Real.exp ((3/2)*s):ℂ)-1) * (t:ℂ))^m *
        (factor ((3/2)*s) t : ℂ)) • WJ 1 := by
  have u : ∀ᵐ t ∂μ, J 1 t = WJ 1 := by
    rw [J_one]
    filter_upwards [tensor_ae (WJ 1) (WJ 1),WJ_ae 1] with t a b
    rw [a,b,eval_one,one_smul]
  filter_upwards [Lp.coeFn_smul (pairings m) (masked m (rows (evolved s)) 0),
      masked_evolved s m 0,Rate.scale_ae ((3/2)*s) (J 1),
      Rate.scaled_ae ((3/2)*s) u] with t e a b c
  rw [signal,e,Pi.smul_apply,a,pow_zero,mul_one,evolved,Rate.evolve,b,c,
    smul_smul,smul_smul]

/-- Coefficient after zooming, written without any singular factor at b = 0. -/
def profile (s : ℝ) (m : ℕ) (t b : ℝ) : ℂ :=
  (window m).f t * (Real.exp (-((b^2-1)*t)/2):ℂ) * pairings m *
  (weight X (b^2*t) * ((Real.exp ((3/2)*s):ℂ)-1) * (t:ℂ))^m *
  (factor ((3/2)*s) (b^2*t) : ℂ)

theorem profile_cont (s : ℝ) (m : ℕ) (t : ℝ) : Continuous (profile s m t) := by
  unfold profile factor
  have h : Continuous fun b : ℝ => weight X (b^2*t) := (weight_cont X).comp (by fun_prop)
  fun_prop

theorem profile_nonzero {s : ℝ} (hs : s ≠ 0) (m : ℕ) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    profile s m t b • WJ 1 ≠ 0 := by
  have ne : ∀ y : ℝ, (Real.exp y : ℂ) ≠ 0 := fun y =>
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine smul_ne_zero ?_ ?_
  · simp only [profile,window,factor,Complex.ofReal_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (weight_ne _ _)) (ne _)) (pairings_ne _))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (weight_ne _ _) (rate_ne_one hs))
        (Complex.ofReal_ne_zero.mpr ht.ne')))) (mul_ne_zero (ne _) (ne _))
  · intro h
    exact one_ne_zero (WJ_inj (h.trans (map_zero WJ).symm))

theorem zoom_evolved (s : ℝ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ t ∂μ, zoom m b (signal m (rows (evolved s))) t =
      profile s m t b • WJ 1 := by
  let x := signal m (rows (evolved s))
  filter_upwards [zoom_ae m b x,Rate.scale_ae (2*Real.log b) x,
    Rate.scaled_ae (2*Real.log b) (signal_evolved s m)] with t e a c
  have h : factor (2*Real.log b) t = b * Real.exp (-((b^2-1)*t)/2) := by
    rw [factor,exp_scale hb,show 2*Real.log b/2 = Real.log b by ring,Real.exp_log hb]
  rw [e,a,c,h,exp_scale hb,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
      smul_smul,smul_smul,smul_smul]
  apply congrArg (fun z : ℂ => z • WJ 1)
  rw [mul_assoc (((b:ℂ)^(2*m+1))⁻¹),mul_assoc (((b:ℂ)^(2*m+1))⁻¹)]
  apply mul_left_cancel₀ (pow_ne_zero (2*m+1) (Complex.ofReal_ne_zero.mpr hb.ne'))
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne'))]
  unfold profile
  simp only [mul_pow,pow_add,pow_mul,pow_one]
  ring

#print axioms signal_evolved
#print axioms profile_nonzero
#print axioms zoom_evolved
end ADM.Quantum.GravJoint.Local
