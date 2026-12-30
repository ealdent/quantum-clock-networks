import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace ModularTime.Undated
open Real

/- The smallest sum of three squared differences from the target chord √2. -/
def bound : ℝ := 15 - 6 * √6

theorem bound_pos : 0 < bound := by
  unfold bound
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]

private lemma polynomial {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 64*t^6 + 256*t^5 + 384*t^4 + 256*t^3 + (96-48*√6)*t^2 +
      (128-96*√6)*t + 144-48*√6 := by
  have hb : √6 ≤ 49/20 := by rw [Real.sqrt_le_iff]; norm_num
  calc
    _ ≤ (64*t^4 + 1472/5*t^3 + 13872/25*t^2 + 70304/125*t + 6648/25) *
          (t - 3/10)^2 + 5416/3125*t + 1542/625 +
          (49/20 - √6) * (48*t^2 + 96*t + 48) := by
            have : 0 ≤ 49/20 - √6 := sub_nonneg.mpr hb
            positivity
    _ = _ := by ring

private lemma sqTest {x y : ℝ} (hy : 1/2 ≤ y) (hs : x^2 + y^2 = 1) :
    (8 * √2 * (1+y) * x)^2 ≤ (8 * x^2 * (1+2*y^2) + 6 * √6 - 9)^2 := by
  have ht : 0 ≤ y - 1/2 := sub_nonneg.mpr hy
  have hp := mul_nonneg (sq_nonneg (2*y-1)) (polynomial ht)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    show x^2 = 1-y^2 by linarith]
  linear_combination hp - 36 * Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)

theorem symmetric {x y : ℝ} (hy : 1/2 ≤ y) (hs : x^2 + y^2 = 1) :
    bound ≤ (4*x*y - √2)^2 + 2 * (2*x - √2)^2 := by
  have h6 : 2 ≤ √6 := by
    nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have h0 : 0 ≤ 8*x^2*(1+2*y^2)+6*√6-9 := by
    have : 0 ≤ 8*x^2*(1+2*y^2) := by positivity
    linarith
  have h : 8*√2*(1+y)*x ≤ 8*x^2*(1+2*y^2)+6*√6-9 := by
    nlinarith only [h0, sqTest hy hs]
  unfold bound
  linear_combination h - 3 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

end ModularTime.Undated

