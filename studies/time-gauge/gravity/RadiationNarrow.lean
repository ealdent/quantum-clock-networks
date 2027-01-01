import RadiationFlat
import Mathlib.Analysis.Calculus.MeanValue

/-!
A converse bound for narrow flat packets.  A scalar rescaling can give an
excellent approximation over a finite window, even though it is never exact.
-/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation.Flat

variable {a b c k t : ℝ}

lemma rate_diff_le (hac : a ≤ c) (hck : c ≤ k) :
    rate c - rate k ≤ rate a * (k - c) / 2 := by
  have h := mul_le_mul_of_nonneg_right (rate_antitone hac) (sub_nonneg.mpr hck)
  linarith only [h, rate_drop (u := k) (v := c)]

lemma rate_lipschitz (hac : a ≤ c) (hak : a ≤ k) :
    |rate k - rate c| ≤ rate a * |k - c| / 2 := by
  rcases le_total c k with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (rate_antitone h)), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact rate_diff_le hac h
  · rw [abs_of_nonneg (sub_nonneg.mpr (rate_antitone h)), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub]
    exact rate_diff_le hak h

/-- Error after matching the tangent slope at c and discarding the global phase.
The estimate works to either side of the center. -/
theorem tangent_error (hac : a ≤ c) (hak : a ≤ k) (t : ℝ) :
    ‖wave t (t * rate c) k - wave t (t * rate c) c‖ ≤
      |t| * rate a * (k-c)^2 / 4 := by
  let s := t * rate c
  let x := fun r : ℝ => c + r * (k-c)
  let D := fun r : ℝ => wave t s (x r) * (-(speed t s (x r) : ℂ) * Complex.I)
  let F := fun r : ℝ => wave t s (x r) - wave t s c
  let M := |t| * rate a * (k-c)^2 / 4
  have hd (r : ℝ) : HasDerivAt F ((k-c) • D r) r := by
    have hlin : HasDerivAt x (k-c) r := by
      simpa only [one_mul] using ((hasDerivAt_id' r).mul_const (k-c)).const_add c
    exact ((wave_deriv t s (x r)).scomp r hlin).sub_const _
  have hb (r : ℝ) : HasDerivAt (fun u : ℝ => M * u ^ 2) (2 * M * r) r := by
    convert ((hasDerivAt_id' r).pow 2).const_mul M using 1
    norm_num
    ring
  have hbound (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : ‖(k-c) • D r‖ ≤ 2 * M * r := by
    have hax : a ≤ x r := by
      unfold x
      nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hr.2.le),
        mul_nonneg (sub_nonneg.mpr hak) hr.1]
    have hdiff := rate_lipschitz hac hax
    rw [show x r - c = r * (k-c) by unfold x; ring, abs_mul, abs_of_nonneg hr.1] at hdiff
    unfold D
    rw [norm_smul, norm_mul, norm_wave, one_mul, norm_mul, norm_neg,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [speed, show t * rate (x r) - s = t * (rate (x r) - rate c) by unfold s; ring, abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)) (abs_nonneg (k-c))).trans_eq ?_
    unfold M
    rw [← sq_abs (k-c)]
    ring
  have hf : ContinuousOn F (Icc 0 1) :=
    fun r _ => (hd r).continuousAt.continuousWithinAt
  have h0 : ‖F 0‖ ≤ M * 0 ^ 2 := by simp [F, x]
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (B := fun r => M * r^2) hf (fun r _ => (hd r).hasDerivWithinAt)
    h0 hb hbound (right_mem_Icc.mpr zero_le_one)
  simpa [F, x, M, s] using h1

/-- A variance bound for any unit-modulus wave, using an arbitrary unit reference z. -/
lemma variance_le (hab : a < b) (w : ℝ → ℂ) (hw : Continuous w)
    (hu : ∀ x, ‖w x‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    (b-a) * (1 - ‖(∫ x in a..b, w x) / ((b-a : ℝ) : ℂ)‖ ^ 2) ≤
      ∫ x in a..b, ‖w x - z‖ ^ 2 := by
  let y := (∫ x in a..b, w x) / ((b-a : ℝ) : ℂ)
  have hd : (b-a : ℝ) > 0 := sub_pos.mpr hab
  have hc : ((b-a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hstat : 0 ≤ ‖y‖ ^ 2 + 1 - 2 * (y * conj z).re := by
    have h := sq_nonneg ‖y-z‖
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hz, one_pow] at h
    exact h
  have hp (x : ℝ) : ‖w x - z‖ ^ 2 = 2 - 2 * (w x * conj z).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hu, hz]
    ring
  have hi := (hw.mul (continuous_const (y := conj z))).intervalIntegrable (μ := volume) a b
  have hre : (∫ x in a..b, (w x * conj z).re) = (b-a) * (y * conj z).re := by
    calc
      _ = (∫ x in a..b, w x * conj z).re :=
        Complex.reCLM.intervalIntegral_comp_comm hi
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, ← Complex.re_ofReal_mul,
          ← mul_assoc, show ((b-a : ℝ) : ℂ) * y = (∫ x in a..b, w x) from
            mul_div_cancel₀ _ hc]
  simp_rw [hp]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (show IntervalIntegrable (fun x => 2 * (w x * conj z).re) volume a b by
      apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, hre, intervalIntegral.integral_const, smul_eq_mul]
  change (b-a) * (1 - ‖y‖^2) ≤ _
  linarith only [mul_nonneg hd.le hstat]

lemma quartic_average (a b : ℝ) :
    (∫ k in a..b, (k - (a+b)/2)^4) = (b-a)^5 / 80 := by
  let c := (a+b)/2
  have hd (k : ℝ) : HasDerivAt (fun x => (x-c)^5 / 5) ((k-c)^4) k := by
    convert (((hasDerivAt_id' k).sub_const c).pow 5).div_const 5 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun k => (k-c)^4)
    (fun k _ => hd k) (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold c
  ring

/-- With width w and midpoint c, choose auxiliary time s=t exp(-c/2).
The infidelity is at most (|t| exp(-a/2) w²)² / 1280. -/
theorem narrow_converse (hab : a < b) (t : ℝ) :
    1 - fidelity a b t (t * rate ((a+b)/2)) ≤
      (|t| * rate a * (b-a)^2)^2 / 1280 := by
  let c := (a+b)/2
  let w := wave t (t * rate c)
  let B := |t| * rate a / 4
  have hw : Continuous w := wave_continuous _ _
  have h := variance_le hab w hw (norm_wave _ _) (w c) (norm_wave _ _ _)
  rw [← mul_le_mul_iff_right₀ (sub_pos.mpr hab)]
  refine h.trans ?_
  calc
    _ ≤ ∫ k in a..b, B^2 * (k-c)^4 := by
      apply intervalIntegral.integral_mono_on hab.le
      · exact ((hw.sub continuous_const).norm.pow 2).intervalIntegrable _ _
      · apply Continuous.intervalIntegrable
        fun_prop
      intro k hk
      have hc : a ≤ c := by unfold c; linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) (tangent_error hc hk.1 t) 2).trans_eq ?_
      unfold B
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, quartic_average]
      unfold B
      ring

end Radiation.Flat

#print axioms Radiation.Flat.tangent_error
#print axioms Radiation.Flat.variance_le
#print axioms Radiation.Flat.narrow_converse
