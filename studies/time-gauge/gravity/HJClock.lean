import HJReference

/-! # What the equal-time oscillator data determine on the reference branch

There is no numerical derivative of an observed trajectory in either
estimator. Both are functions of moments on one slice.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
set_option maxHeartbeats 990000

def spectrum (c t k : ℝ) := k^3 * variance (tensorWave c k (datum c) t)
def correlation (c t k : ℝ) := mixed (tensorWave c k (datum c) t)

variable (c t k : ℝ) (hc : c ≠ 0) (hk : 0 < k)
include hc hk

theorem spectral_value :
    spectrum c t k = (hubble c)^2 + k^2 / size c t ^ 2 := by
  have h := parts c k t hc
  have hi := (width_pos c k _ hc hk (damped hc) t).ne'
  have hs := (size_pos c t).ne'
  rw [spectrum, (born c k _ hc hk (damped hc) t).2.2.2]
  field_simp
  linear_combination k * h.1 - 2 * hubble c * size c t * h.2

theorem signed_value :
    2*k*correlation c t k = -hubble c * size c t := by
  rw [correlation, mixed_value c k _ hc hk (damped hc) t]
  have hi := (width_pos c k _ hc hk (damped hc) t).ne'
  field_simp
  linear_combination (parts c k t hc).2

def inferredSize (k P C : ℝ) := Real.sqrt ((k^2 + (2*k*C)^2)/P)
def inferredRate (k P C : ℝ) := -(2*k*C)/inferredSize k P C
def inferredTime (k P C : ℝ) := Real.log (inferredSize k P C) / inferredRate k P C

theorem infer_size :
    inferredSize k (spectrum c t k) (correlation c t k) = size c t := by
  have hs := size_pos c t
  rw [inferredSize, signed_value c t k hc hk, spectral_value c t k hc hk]
  have hn : hubble c ^ 2 + k^2 / size c t ^ 2 ≠ 0 := by positivity
  rw [show (k^2 + (-hubble c * size c t)^2) / (hubble c ^ 2 + k^2/size c t ^ 2) =
      size c t ^ 2 by rw [div_eq_iff hn]; field_simp; ring, Real.sqrt_sq hs.le]

theorem infer_rate :
    inferredRate k (spectrum c t k) (correlation c t k) = hubble c := by
  rw [inferredRate, infer_size c t k hc hk, signed_value c t k hc hk, neg_mul,
    neg_neg, mul_div_cancel_right₀ _ (size_pos c t).ne']

theorem infer_time :
    inferredTime k (spectrum c t k) (correlation c t k) = t := by
  rw [inferredTime, infer_size c t k hc hk, infer_rate c t k hc hk, size, Real.log_exp,
    mul_div_cancel_left₀ _ (show hubble c ≠ 0 from div_ne_zero (neg_ne_zero.mpr hc) (by norm_num))]

theorem compare_readings :
    inferredTime k (spectrum c t k) (correlation c t k) = reading c (slice c t) := by
  rw [reads c t hc, infer_time c t k hc hk]

omit hk in
theorem two_powers :
    (4 * spectrum c t 1 - spectrum c t 2)/3 = hubble c ^ 2 ∧
    (spectrum c t 2 - spectrum c t 1)/3 = 1/(size c t)^2 := by
  rw [spectral_value c t 1 hc one_pos, spectral_value c t 2 hc (by norm_num)]
  constructor <;> ring

theorem reversal :
    spectrum (-c) (-t) k = spectrum c t k ∧
    correlation (-c) (-t) k = -correlation c t k := by
  have h : hubble (-c) = -hubble c := by unfold hubble; ring
  have hs : size (-c) (-t) = size c t := by rw [size, h, neg_mul_neg, size]
  rw [spectral_value _ _ _ (neg_ne_zero.mpr hc) hk, spectral_value _ _ _ hc hk,
    hs, h, neg_sq]
  refine ⟨rfl,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hk.ne')
  rw [signed_value _ _ _ (neg_ne_zero.mpr hc) hk, mul_neg,
    signed_value _ _ _ hc hk, hs, h, neg_neg, neg_mul, neg_neg]

#print axioms two_powers
#print axioms compare_readings
#print axioms reversal
#print axioms spectral_value
#print axioms signed_value
#print axioms infer_size
#print axioms infer_rate
#print axioms infer_time
end ADM.Quantum.HJ.Flow
