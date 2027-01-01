import ModularTime.AreaOrbitSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Fourier representation of an angle of a sinusoidal displacement.
The zero term uses the division-by-zero convention on real numbers. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real
set_option maxHeartbeats 1200000

def mode (r : ℝ) (k : ℕ) := (r^k - (-r)^k) / k

theorem positive_argument {z : ℂ} (h : 0 < z.re) :
    z.arg = arctan (z.im / z.re) := by
  rw [← Complex.tan_arg]
  exact (arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h))).symm

theorem angle_sum {x y : ℝ} (h : x^2+y^2 < 1) :
    arctan (y/(1+x)) + arctan (y/(1-x)) =
    arctan (2*y/(1-(x^2+y^2))) := by
  have hp : 0 < 1+x := by nlinarith
  have hm : 0 < 1-x := by nlinarith
  have hl : y/(1+x)*(y/(1-x)) < 1 := by
    rw [div_mul_div_comm,div_lt_one (by positivity)]
    linarith
  rw [arctan_add hl]
  congr 1
  have h0 : 0 < 1-(x^2+y^2) := by linarith
  have h1 : 0 < 1-y/(1+x)*(y/(1-x)) := by linarith
  rw [div_eq_div_iff h1.ne' h0.ne']
  field_simp
  ring

theorem circle_series (r t : ℝ) (hr : |r| < 1) :
    HasSum (fun k : ℕ => r^k / (k:ℝ) * sin (k*t))
      (arctan (r*sin t / (1-r*cos t))) := by
  let z := (r:ℂ)*Complex.exp (t*Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    exact hr
  have hp : 0 < (1-z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)
  have he (k : ℕ) :
      Complex.imCLM (z^k/k) = r^k / (k:ℝ) * sin (k*t) := by
    unfold z
    rw [Complex.imCLM_apply,← Complex.ofReal_natCast, Complex.div_ofReal_im,mul_pow,
      ← Complex.exp_nat_mul, ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    ring
  have he' : Complex.imCLM (-Complex.log (1-z)) =
      arctan (r*sin t / (1-r*cos t)) := by
    rw [Complex.imCLM_apply,Complex.neg_im,Complex.log_im,positive_argument hp]
    unfold z
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_sin,← Complex.ofReal_cos,neg_div]
  have h := Complex.imCLM.hasSum (Complex.hasSum_taylorSeries_neg_log hz)
  simp_rw [he,he'] at h
  exact h

theorem angle_series {r : ℝ} (t : ℝ) (hr : |r| < 1) :
    HasSum (fun k : ℕ => mode r k * sin (k*t))
      (arctan (2*r/(1-r^2)*sin t)) := by
  have hn : |-r| < 1 := by rwa [abs_neg]
  have h := (circle_series r t hr).sub (circle_series (-r) t hn)
  have he : (r*cos t)^2+(r*sin t)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have ht := angle_sum (x:=r*cos t) (y:=r*sin t)
    (by rw [he]; nlinarith only [(abs_lt.mp hr).1,(abs_lt.mp hr).2])
  rw [he] at ht
  have hf : arctan (r*sin t/(1-r*cos t)) - arctan (-r*sin t/(1- -r*cos t)) =
      arctan (2*r/(1-r^2)*sin t) := by
    simp only [neg_mul,neg_div,arctan_neg,sub_neg_eq_add]
    rw [show 2*r/(1-r^2)*sin t = 2*(r*sin t)/(1-r^2) by ring,← ht]
    exact add_comm _ _
  rw [hf] at h
  convert h using 1
  funext k
  simp only [mode,sub_div,sub_mul]

end ModularTime.Gowdy.Typical
