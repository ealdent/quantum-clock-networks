import ModularTime.PlanarGap

noncomputable section
namespace ModularTime.Undated
open Real

def chord (a : ℝ) := (2 * sin a - √2)^2

private lemma halfBound {x y u : ℝ} (hx : 0 ≤ x) (hy : 1/2 ≤ y)
    (h : x^2 + y^2 = 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ √2*x - (2*x^2-1)*(1+u) := by
  have h1 : x ≤ 7/8 := by nlinarith [sq_nonneg (y-1/2)]
  have h2 : 4/3 ≤ √2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rcases le_total (2*x^2-1) 0 with q|q
  · exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg q (by linarith))
      (by positivity))
  · nlinarith only [mul_le_mul_of_nonneg_left hu' q, mul_le_mul_of_nonneg_right h2 hx,
      mul_le_mul_of_nonneg_left h1 hx, h1]

private lemma squares (b c : ℝ) :
    (sin b)^2 + (sin c)^2 = 1 - (1-2*sin ((b+c)/2)^2)*(2*cos ((b-c)/2)^2-1) := by
  have h := Real.cos_add_cos (2*b) (2*c)
  rw [show (2*b+2*c)/2 = 2*((b+c)/2) by ring,
      show (2*b-2*c)/2 = 2*((b-c)/2) by ring,
      Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul] at h
  rw [Real.sin_sq, Real.sin_sq, Real.sin_sq]
  linarith

private lemma bisect {b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hb : (b+c)/2 ≤ π/3) :
    2 * chord ((b+c)/2) ≤ chord b + chord c := by
  have hx := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b+c)/2 by linarith)
    (by linarith [Real.pi_pos])
  have hy : 1/2 ≤ cos ((b+c)/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hb
  have hu : 0 ≤ cos ((b-c)/2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  have hu' := Real.cos_le_one ((b-c)/2)
  have H := halfBound hx hy (Real.sin_sq_add_cos_sq _) hu hu'
  unfold chord
  linear_combination 8 * mul_nonneg (sub_nonneg.mpr hu') H -
    4 * squares b c + 4 * √2 * Real.sin_add_sin b c

theorem largeAngle {a b c : ℝ} (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h : a+b+c = π) (ha : π/3 ≤ a) :
    bound ≤ chord a + chord b + chord c := by
  have hb : (b+c)/2 ≤ π/3 := by linarith
  have hy : 1/2 ≤ cos ((b+c)/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hb
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_left (bisect b0 c0 hb) (chord a))
  have hs : sin a = 2 * sin ((b+c)/2) * cos ((b+c)/2) := by
    rw [show a = π-2*((b+c)/2) by linarith, Real.sin_pi_sub, Real.sin_two_mul]
  unfold chord
  rw [hs, show 2*(2*sin ((b+c)/2) * cos ((b+c)/2)) =
    4*sin ((b+c)/2)*cos ((b+c)/2) by ring]
  exact symmetric hy (Real.sin_sq_add_cos_sq _)

end ModularTime.Undated

