import RadiationBands

/-!
A uniform oscillatory-integral estimate for the *same* flat packet at all
times.  First bound the integral away from the possible stationary point.
The argument is an explicit first-derivative van der Corput estimate.
-/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation.Flat

/-- t is physical time and s is an arbitrary auxiliary time. -/
def wave (t s k : ℝ) : ℂ := phase (t * H k - s * k)

def speed (t s k : ℝ) : ℝ := t * rate k - s

def slopeInv (t s k : ℝ) : ℝ := t * rate k / 2 / (speed t s k)^2

def boundary (t s k : ℝ) : ℂ := wave t s k * Complex.I * ((speed t s k)⁻¹ : ℝ)

def error (t s k : ℝ) : ℂ := wave t s k * Complex.I * (slopeInv t s k : ℂ)

lemma wave_continuous (t s : ℝ) : Continuous (wave t s) := by
  unfold wave phase H
  fun_prop

lemma speed_continuous (t s : ℝ) : Continuous (speed t s) := by
  unfold speed rate
  fun_prop

lemma rate_pos (x : ℝ) : 0 < rate x := Real.exp_pos _

lemma rate_antitone : Antitone rate := by
  intro a b hab
  exact Real.exp_le_exp.mpr (by linarith)

lemma speed_antitone {t : ℝ} (ht : 0 < t) (s : ℝ) : Antitone (speed t s) := by
  intro a b hab
  exact sub_le_sub (mul_le_mul_of_nonneg_left (rate_antitone hab) ht.le) le_rfl

lemma speed_deriv (t s x : ℝ) :
    HasDerivAt (speed t s) (-(t * rate x / 2)) x := by
  unfold speed rate
  convert ((((hasDerivAt_id' x).neg.div_const 2).exp).const_mul t).sub_const s using 1
  simp only [Pi.neg_apply]
  ring

lemma reciprocal_deriv {t s x : ℝ} (h : speed t s x ≠ 0) :
    HasDerivAt (fun y => (speed t s y)⁻¹) (slopeInv t s x) x := by
  simpa only [neg_neg, slopeInv] using (speed_deriv t s x).inv h

lemma wave_deriv (t s x : ℝ) :
    HasDerivAt (wave t s) (wave t s x * (-(speed t s x : ℂ) * Complex.I)) x := by
  have hd : HasDerivAt (fun y => t * H y - s * y) (speed t s x) x := by
    simpa only [speed, mul_one] using
      ((H_deriv x).const_mul t).sub ((hasDerivAt_id' x).const_mul s)
  unfold wave phase
  simpa only [Complex.ofReal_neg, Pi.neg_apply]
    using (hd.neg.ofReal_comp.mul_const Complex.I).cexp

lemma boundary_deriv {t s x : ℝ} (h : speed t s x ≠ 0) :
    HasDerivAt (boundary t s) (wave t s x + error t s x) x := by
  convert ((wave_deriv t s x).mul_const Complex.I).mul
    (reciprocal_deriv h).ofReal_comp using 1
  unfold error
  rw [Complex.ofReal_inv]
  have hn : (speed t s x : ℂ) ≠ 0 := by exact_mod_cast h
  have hi : -(speed t s x : ℂ) * Complex.I * Complex.I = (speed t s x : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]
    ring
  rw [mul_assoc (wave t s x) _ Complex.I, hi, mul_assoc _ (speed t s x : ℂ), mul_inv_cancel₀ hn, mul_one]

lemma norm_wave (t s x : ℝ) : ‖wave t s x‖ = 1 := norm_phase _

lemma norm_boundary (t s x : ℝ) :
    ‖boundary t s x‖ = |(speed t s x)⁻¹| := by
  simp [boundary, norm_wave, Complex.norm_real]

lemma norm_error {t : ℝ} (ht : 0 < t) (s x : ℝ) :
    ‖error t s x‖ = slopeInv t s x := by
  have h : 0 ≤ slopeInv t s x := by
    have hp := rate_pos x
    unfold slopeInv
    positivity
  simp [error, norm_wave, Complex.norm_real, abs_of_nonneg h]

lemma reciprocal_continuous {a b t s : ℝ}
    (hn : ∀ x ∈ uIcc a b, speed t s x ≠ 0) :
    ContinuousOn (slopeInv t s) (uIcc a b) := by
  unfold slopeInv
  apply ContinuousOn.div₀
  · unfold rate
    fun_prop
  · exact ((speed_continuous t s).pow 2).continuousOn
  · exact fun x hx => pow_ne_zero _ (hn x hx)

/-- The endpoint terms and the integrated absolute error telescope. -/
lemma by_parts {a b t s : ℝ} (hab : a ≤ b) (ht : 0 < t)
    (hn : ∀ x ∈ uIcc a b, speed t s x ≠ 0) :
    ‖∫ x in a..b, wave t s x‖ ≤
      |(speed t s b)⁻¹| + |(speed t s a)⁻¹| + ((speed t s b)⁻¹ - (speed t s a)⁻¹) := by
  have hw := (wave_continuous t s).intervalIntegrable (μ := volume) a b
  have hr := reciprocal_continuous hn
  have he : ContinuousOn (error t s) (uIcc a b) :=
    ((wave_continuous t s).continuousOn.mul continuousOn_const).mul
      (Complex.continuous_ofReal.comp_continuousOn hr)
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => wave t s x + error t s x)
    (fun x hx => boundary_deriv (hn x hx)) (hw.add he.intervalIntegrable)
  rw [intervalIntegral.integral_add hw he.intervalIntegrable] at hid
  have he' : ‖∫ x in a..b, error t s x‖ ≤ (speed t s b)⁻¹ - (speed t s a)⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    simp_rw [norm_error ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => reciprocal_deriv (hn x hx)) hr.intervalIntegrable
  rw [eq_sub_of_add_eq hid]
  refine (norm_sub_le _ _).trans (add_le_add ?_ he')
  simpa only [norm_boundary] using norm_sub_le (boundary t s b) (boundary t s a)

/-- A sign-definite tail costs at most 2 / δ, independent of its length and s. -/
theorem tail {a b t s δ : ℝ} (hab : a ≤ b) (ht : 0 < t) (hδ : 0 < δ)
    (hside : δ ≤ speed t s b ∨ speed t s a ≤ -δ) :
    ‖∫ x in a..b, wave t s x‖ ≤ 2 / δ := by
  have hm := speed_antitone ht s
  have hn : ∀ x ∈ uIcc a b, speed t s x ≠ 0 := by
    rw [uIcc_of_le hab]
    intro x hx
    rcases hside with h | h
    · exact (hδ.trans_le (h.trans (hm hx.2))).ne'
    · exact ((hm hx.1).trans_lt (h.trans_lt (neg_lt_zero.mpr hδ))).ne
  refine (by_parts hab ht hn).trans ?_
  rcases hside with h | h
  · have hb := hδ.trans_le h
    have ha := hb.trans_le (hm hab)
    rw [abs_of_pos (inv_pos.mpr hb), abs_of_pos (inv_pos.mpr ha)]
    have hi := (inv_le_inv₀ hb hδ).mpr h
    rw [div_eq_mul_inv]
    linarith
  · have ha := h.trans_lt (neg_lt_zero.mpr hδ)
    have hb := (hm hab).trans_lt ha
    rw [abs_of_neg (inv_lt_zero.mpr hb), abs_of_neg (inv_lt_zero.mpr ha)]
    have hi := (inv_le_inv₀ (neg_pos.mpr ha) hδ).mpr
      (show δ ≤ -speed t s a by linarith)
    rw [inv_neg] at hi
    rw [div_eq_mul_inv]
    linarith

end Radiation.Flat

#print axioms Radiation.Flat.wave_deriv
#print axioms Radiation.Flat.boundary_deriv
#print axioms Radiation.Flat.tail
