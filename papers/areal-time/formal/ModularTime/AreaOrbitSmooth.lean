import ModularTime.AreaOrbitReadout

/-! The marginal of the radial measurement is a noisy version of
dilation. Convert its relative variance to an absolute angle error. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set
set_option maxHeartbeats 1050000

theorem angle_relative (x y : ℝ) :
    |y| * |arctan x-arctan y| ≤ 8*|x-y| := by
  rcases le_total |y| (2*|x-y|) with h|h
  · have hu : |arctan x-arctan y| ≤ 4 := by
      linarith only [abs_sub (arctan x) (arctan y),angle_cap x,angle_cap y]
    linarith only [mul_le_mul h hu (abs_nonneg _) (by positivity : 0 ≤ 2*|x-y|)]
  have hd (z : ℝ) (hz : z ∈ uIcc y x) : ‖|y| * (1/(1+z^2))‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |y| * (1/(1+z^2))),
        ← mul_div_assoc,mul_one,div_le_one (by positivity)]
    have hc : |y| ≤ |z-y|+|z| := by
      simpa [abs_sub_comm z y] using (abs_add_le (y-z) z)
    linarith only [hc,abs_sub_left_of_mem_uIcc hz,h,sq_nonneg (1-|z|),sq_abs z]
  have ht := (convex_uIcc (𝕜:=ℝ) y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((hasDerivAt_arctan z).const_mul |y|).hasDerivWithinAt) hd
    left_mem_uIcc right_mem_uIcc
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_abs,Real.norm_eq_abs] at ht
  linarith only [ht,abs_nonneg (x-y)]

theorem smooth_relative {b : ℝ} (hb : 1 ≤ b) (x q : ℝ) :
    (1+q^2)*(arctan (b*x)-arctan (b*q))^2 ≤ 65*b^2*(x-q)^2 := by
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (angle_lip (b*x) (b*q)) 2
  have h1 := pow_le_pow_left₀ (by positivity) (angle_relative (b*x) (b*q)) 2
  rw [sq_abs,sq_abs,← mul_sub,mul_pow] at h0
  rw [mul_pow,sq_abs,sq_abs,mul_pow,mul_pow,sq_abs,← mul_sub,mul_pow] at h1
  have h2 : 1 ≤ b^2 := by nlinarith
  linarith only [h0,h1, mul_le_mul_of_nonneg_right h2
    (show 0 ≤ q^2*(arctan (b*x)-arctan (b*q))^2 by positivity)]

end ModularTime.Gowdy.Typical
