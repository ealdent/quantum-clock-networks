import HJModeNorm
import HJUVSelection

/-! # A common boundary condition and its measured consequences

Damping and a finite high-frequency limit select one constant cubic
datum for a given sign of c. The results below concern this profile.
They do not assert uniqueness for frequency-dependent data.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open Riccati
set_option maxHeartbeats 1050000

def datum (c : ℝ) : ℂ := if 0 < c then Complex.I else -Complex.I

theorem damped {c : ℝ} (hc : c ≠ 0) : 0 < c*(datum c).im := by
  rcases lt_or_gt_of_ne hc with h | h
  · simp only [datum, if_neg (not_lt.mpr h.le), Complex.neg_im, Complex.I_im]
    linarith
  · simp [datum,h]

theorem datum_fraction (c a k : ℝ) (hc : c ≠ 0) :
    y (datum c) (modeArg c a k) =
      ((4:ℂ)*k/(c*a))^2 / (1-Complex.I*(4*k/(c*a))) := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [datum, if_neg (not_lt.mpr h.le), (minus _).2, modeArg, abs_of_neg h]
    push_cast
    rw [neg_mul, div_neg_eq_neg_div, neg_sq, mul_neg, ← sub_eq_add_neg]
  · rw [datum, if_pos h, (plus _).2, modeArg, abs_of_pos h]
    push_cast
    rfl

theorem reference_relation (c a k : ℝ) (hc : c ≠ 0) (ha : 0 < a) :
    2 * (((hubble c * a:ℝ):ℂ) + Complex.I*k) *
      modeWidth c a k (datum c) = -((a^2*k^2:ℝ):ℂ) := by
  have h : 1 - Complex.I * (4*(k:ℂ)/((c:ℂ)*a)) ≠ 0 := by
    intro e
    have hn := congrArg Complex.re e
    rw [← Complex.ofReal_mul, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_mul, ← Complex.ofReal_div] at hn
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hn
    exact one_ne_zero hn
  rw [modeWidth, datum_fraction c a k hc, hubble]
  push_cast
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc' := Complex.ofReal_ne_zero.mpr hc
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff h]
  field_simp
  ring

theorem parts (c k t : ℝ) (hc : c ≠ 0) :
    let K := width c k (datum c) t
    2 * (hubble c * size c t * K.re - k * K.im) = -(size c t ^ 2 * k^2) ∧
    hubble c * size c t * K.im + k * K.re = 0 := by
  have e := reference_relation c _ k hc (size_pos c t)
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero,
    one_mul, zero_add, sub_zero, add_zero, neg_zero, sub_self] at er ei
  dsimp only [width]
  constructor <;> linarith

#print axioms damped
#print axioms datum_fraction
#print axioms reference_relation
#print axioms parts
end ADM.Quantum.HJ.Flow
