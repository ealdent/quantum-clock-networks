import ModularTime.AreaHistoryCusp

/-! A weighted remainder from elementary bounds on the radius,
normalized amplitude product and half-angle in the transported frame. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Cov
set_option maxHeartbeats 1250000

def err (L : ℝ) := L^2 + 4*(L^2*(2+L)*L+L)
variable {L h j r s x y k a : ℝ}

theorem sine_square (hL : 0 ≤ L) (hh : 0 ≤ h) (hj : 1 ≤ j)
    (hx : |x-j*h| ≤ L*h/j) :
    |sin x^2 - sin (j*h)^2| ≤ (2+L)*L*h^2 := by
  have h0 : 0 < j := one_pos.trans_le hj
  have he : sin x^2 - sin (j*h)^2 = sin (x+j*h)*sin (x-j*h) := by
    rw [Real.sin_add,Real.sin_sub]
    linarith only [congrArg (sin x^2 * ·) (Real.sin_sq_add_cos_sq (j*h)),
      congrArg (sin (j*h)^2 * ·) (Real.sin_sq_add_cos_sq x)]
  have ht : |x+j*h| ≤ (2+L)*j*h := by
    have ha := hx.trans (div_le_self (mul_nonneg hL hh) hj)
    have hb := mul_le_mul_of_nonneg_left hj (mul_nonneg hL hh)
    rw [abs_le] at ha ⊢
    constructor <;> linarith only [ha.1,ha.2,hb,mul_nonneg h0.le hh]
  rw [he,abs_mul]
  refine (mul_le_mul (Real.abs_sin_le_abs.trans ht)
    (Real.abs_sin_le_abs.trans hx) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem polar_error (hL : 0 ≤ L) (hh : 0 ≤ h) (hj : 1 ≤ j) (ha : 0 < a)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : a*r ≤ L) (hs' : a*s ≤ L)
    (hu : r+s ≤ 1) (hd : |a*(r-s)| ≤ L*h)
    (hk : |a*r*(a*s)-k| ≤ L/j^2) (hx : |x-y-j*h| ≤ L*h/j) :
    |a^2*(polar r x).loss (polar s y) - 4*k*sin (j*h)^2| ≤ err L*h^2 := by
  have h0 := one_pos.trans_le hj
  have he : |a*r*(a*s)| ≤ L^2 := by
    rw [abs_of_nonneg (by positivity),sq]
    exact mul_le_mul hr' hs' (by positivity) hL
  have h1 := mul_le_mul he (sine_square hL hh hj hx) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1
  have h2 := mul_le_mul hk (Real.sin_sq_le_sq (x:=j*h)) (sq_nonneg _) (by positivity)
  have h3 : |(a*r*(a*s)-k)*sin (j*h)^2| ≤ L*h^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (sin (j*h)))]
    exact h2.trans_eq (by field_simp)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_left (polar_radial hr hs hu) (sq_nonneg a)
  have h6 := mul_nonneg (sq_nonneg a) (sq_nonneg (√(1+r^2)-√(1+s^2)))
  rw [polar_gap,abs_le]
  rw [abs_le] at h1 h3
  unfold err
  constructor
  · linarith only [h1.1,h3.1,h5,mul_nonneg (sq_nonneg a) (sq_nonneg (r-s)),
      mul_nonneg (sq_nonneg L) (sq_nonneg h)]
  · linarith only [h1.2,h3.2,h4,h6]

theorem price_error {P D K R : ℝ} (hn : 0 ≤ P) (hD : D = P*(P+4))
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hk : k ≤ K) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hj : 1 ≤ j) (ha : j^2 ≤ a)
    (hd : |a^2*D - 4*k*sin (j*h)^2| ≤ R*h^2) :
    |a^2*P-k*sin (j*h)^2| ≤ (R+(4*K+R)^2)*h^2 := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he : 4*a^2*P ≤ a^2*D := by
    rw [hD]
    linarith only [sq_nonneg (a*P)]
  have hm : a*P ≤ (4*K+R)*h^2 := by
    apply le_of_mul_le_mul_left _ ha'
    have h1 := mul_le_mul hk (Real.sin_sq_le_sq (x:=j*h)) (sq_nonneg _) hK
    have h2 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*K*h^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left ((one_le_pow₀ (n:=2) hj).trans ha)
      (mul_nonneg hR (sq_nonneg h))
    linarith only [he,(abs_le.mp hd).2,h1,h2,h3,mul_nonneg (sq_nonneg a) hn]
  have ht := pow_le_pow_left₀ (mul_nonneg ha'.le hn) hm 2
  have hy : h^4 ≤ h^2 := pow_le_pow_of_le_one hh hu (by omega)
  have hs : (a*P)^2 ≤ (4*K+R)^2*h^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hy (sq_nonneg (4*K+R))]
  rw [hD,abs_le] at hd
  rw [abs_le]
  constructor <;> linarith only [hs,hd.1,hd.2,sq_nonneg (a*P),
    mul_nonneg hR (sq_nonneg h),mul_nonneg (sq_nonneg (4*K+R)) (sq_nonneg h)]

end ModularTime.Gowdy.History
