import ModularTime.AreaHistoryTail

/-! The transported covariance has a scalar radius and a double angle.
The radial difference controls small errors in the angular separation. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Cov
set_option maxHeartbeats 1100000

def polar (r x : ℝ) : Cov :=
  ⟨√(1+r^2) + r*cos (2*x),√(1+r^2) - r*cos (2*x),r*sin (2*x)⟩

variable {r s x y a b δ : ℝ}

theorem polar_ground (r x : ℝ) : (polar r x).ground := by
  have hw := Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)
  have hc : (r*cos (2*x))^2 ≤ r^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      linarith only [sin_sq_add_cos_sq (2*x),sq_nonneg (sin (2*x))])
  constructor
  · change 0 < √(1+r^2) + r*cos (2*x)
    have hn : |r*cos (2*x)| < √(1+r^2) := by
      rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
      linarith
    linarith only [(abs_lt.mp hn).1]
  · simp only [polar,Cov.det]
    linarith only [hw,congrArg (r^2 * ·) (sin_sq_add_cos_sq (2*x))]

theorem polar_gap (r s x y : ℝ) :
    (polar r x).loss (polar s y) =
      (r-s)^2 - (√(1+r^2)-√(1+s^2))^2 + 4*r*s*sin (x-y)^2 := by
  have ht : cos (2*x)*cos (2*y)+sin (2*x)*sin (2*y) = 1-2*sin (x-y)^2 := by
    rw [← Real.cos_sub,← mul_sub,cos_two_mul]
    linarith only [sin_sq_add_cos_sq (x-y)]
  simp only [polar,loss,form]
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+r^2),
    Real.sq_sqrt (by positivity : 0 ≤ 1+s^2),congrArg (2*r*s * ·) ht]

theorem polar_radial (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : r+s ≤ 1) :
    4*(√(1+r^2)-√(1+s^2))^2 ≤ (r-s)^2 := by
  let u := √(1+r^2)
  let v := √(1+s^2)
  have hu' : 1 ≤ u := by
    simpa only [u,sqrt_one] using sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r) : 1 ≤ 1+r^2)
  have hv' : 1 ≤ v := by
    simpa only [v,sqrt_one] using sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg s) : 1 ≤ 1+s^2)
  have he : (u-v)*(u+v) = (r-s)*(r+s) := by
    unfold u v
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+r^2),
      Real.sq_sqrt (by positivity : 0 ≤ 1+s^2)]
  have h1 : 2^2 ≤ (u+v)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 := pow_le_pow_left₀ (add_nonneg hr hs) hu 2
  have h3 := congrArg (fun z => z^2) he
  simp only [mul_pow] at h3
  change 4*(u-v)^2 ≤ (r-s)^2
  linarith only [h3,mul_le_mul_of_nonneg_left h1 (sq_nonneg (u-v)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (r-s))]

theorem sine_change (x y : ℝ) : sin x ^ 2 ≤ 2*(sin y ^ 2 + (x-y)^2) := by
  have hh : (sin x-sin y)^2 ≤ (x-y)^2 := by
    rw [Real.sin_sub_sin,mul_pow]
    have ht := mul_le_of_le_one_right (sq_nonneg (2*sin ((x-y)/2)))
      (show cos ((x+y)/2)^2 ≤ 1 by
        linarith only [sin_sq_add_cos_sq ((x+y)/2),sq_nonneg (sin ((x+y)/2))])
    linarith only [ht,sin_sq_le_sq (x:=(x-y)/2)]
  linarith only [hh,sq_nonneg (sin x-2*sin y)]

/-- a and b are lower and upper amplitude scales. Both have order
j^(-d). The half phase x-y differs from the ideal angle z by at most
the separation δ once j is sufficiently large. -/
theorem phase_price (ha : 0 ≤ a) (hr : a ≤ r) (hs : a ≤ s)
    (hr' : r ≤ b) (hs' : s ≤ b) (hu : r+s ≤ 1)
    (hd : (a*δ)^2 ≤ (r-s)^2) (hd' : (r-s)^2 ≤ (b*δ)^2)
    (z : ℝ) (hz : (x-y-z)^2 ≤ δ^2) :
    a^2*(δ^2+sin z ^ 2) ≤ 4*(polar r x).loss (polar s y) ∧
    (polar r x).loss (polar s y) ≤ 9*b^2*(δ^2+sin z ^ 2) := by
  have hp := ha.trans hr
  have hq := ha.trans hs
  have h1 : a^2 ≤ r*s := by rw [sq]; exact mul_le_mul hr hs ha hp
  have h2 : r*s ≤ b^2 := by rw [sq]; exact mul_le_mul hr' hs' hq (hp.trans hr')
  have h3 : sin z ^ 2 ≤ 2*(sin (x-y)^2+δ^2) := by
    linarith only [sine_change z (x-y),hz]
  have h4 : sin (x-y)^2 ≤ 2*(sin z ^ 2+δ^2) := by
    linarith only [sine_change (x-y) z,hz]
  rw [polar_gap]
  constructor
  · linarith only [polar_radial hp hq hu,hd,
      mul_le_mul_of_nonneg_left h3 (sq_nonneg a),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (sin (x-y))),
      mul_nonneg (sq_nonneg a) (sq_nonneg (sin (x-y)))]
  · linarith only [hd',sq_nonneg (√(1+r^2)-√(1+s^2)),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg b),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (sin (x-y))),
      mul_nonneg (sq_nonneg b) (sq_nonneg (sin z))]

end ModularTime.Gowdy.History
