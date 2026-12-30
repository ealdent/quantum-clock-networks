import TensorCubicBase

/-! # A primitive with regular Euclidean endpoint for the three-mode source -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

def numerator (z : ℂ) := 1/z + T.offset + T.slope*z

def integral (z : ℂ) := numerator T z * Complex.exp (-(T.sum:ℂ)*z)

def ratio (z : ℂ) := numerator T z / denominator T z

theorem divided (h : denominator T z ≠ 0) :
    packet T z * ratio T z = integral T z := by
  rw [combined,ratio,integral]
  field_simp

theorem numerator_rate (hz : z ≠ 0) :
    HasDerivAt (numerator T) (-(1:ℂ)/z^2 + T.slope) z := by
  have e := (hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz
  convert (e.add_const (T.offset:ℂ)).add ((hasDerivAt_id' z).const_mul (T.slope:ℂ)) using 1
  ring

theorem transport (hz : z ≠ 0) :
    -(1:ℂ)/z^2 + T.slope - T.sum*numerator T z = -denominator T z / z^2 := by
  have e : (T.slope:ℂ) * T.sum = T.prod := by exact_mod_cast T.slope_eq
  have h : (T.offset:ℂ) * T.sum = T.pairs + T.slope := by exact_mod_cast T.offset_eq
  rw [numerator,polynomial]
  field_simp
  linear_combination -z^2 * h - z^3 * e

theorem integral_rate (hz : z ≠ 0) :
    HasDerivAt (integral T) (-packet T z / z^2) z := by
  have e := ((hasDerivAt_id' z).const_mul (-(T.sum:ℂ))).cexp
  convert (numerator_rate T hz).mul e using 1
  rw [combined]
  linear_combination -Complex.exp (-(T.sum:ℂ)*z) * transport T hz

theorem end_decay : Tendsto (fun x : ℝ => integral T x) atTop (𝓝 0) := by
  have t := tendsto_id.const_mul_atTop T.positive
  have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp t
  have u := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t
  have a := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const T.offset).mul e
  have h := a.add ((u.div_const T.sum).const_mul T.slope)
  simp only [mul_zero,zero_div,add_zero] at h
  have w := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_zero] at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [integral,numerator,Function.comp_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_exp,Complex.ofReal_neg,id_eq,pow_one,
    neg_mul]
  have hn := T.ne
  have hq := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp

#print axioms divided
#print axioms transport
#print axioms integral_rate
#print axioms end_decay

end ADM.Quantum.HJ.TensorCubic
