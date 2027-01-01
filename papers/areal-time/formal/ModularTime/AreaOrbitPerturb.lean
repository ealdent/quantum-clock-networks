import ModularTime.AreaOrbitChange

/-! State-dependent accuracy of replacing the Hankel phases by linear
ones. The subtracted reference response uses the true shear. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1300000
variable {A e x y χ h : ℝ}

def residual (A e x y χ : ℝ) :=
  arctan (A*sin y+χ*(1+e+A*cos y))-arctan χ-arctan (A*sin x)

theorem residual_cap (A e x y χ : ℝ) : |residual A e x y χ| ≤ 6 := by
  let m := A*sin y+χ*(1+e+A*cos y)
  unfold residual
  exact (abs_sub _ _).trans (by
    linarith only [angle_cap m,angle_cap χ,angle_cap (A*sin x),
      abs_sub (arctan m) (arctan χ)])

theorem amplitude (he : 0 ≤ e) (ha : A^2 ≤ (1+e)^2-1) :
    |A| ≤ e+2*√e := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [ha,he,Real.sq_sqrt he,mul_nonneg he (sqrt_nonneg e)]

theorem residual_order (he : 0 ≤ e) (ha : A^2 ≤ (1+e)^2-1)
    (hy : |y-x| ≤ h) (hc : |χ| ≤ h) :
    |residual A e x y χ| ≤ (4*e + 6*√e)*h := by
  have hh := (abs_nonneg _).trans hc
  let m := A*sin y+χ*(1+e+A*cos y)
  let b := A*sin x
  have hd : |m-(b+χ)| ≤ (e+2*|A|)*h := by
    rw [show m-(b+χ) = A*(sin y-sin x)+χ*(e+A*cos y) by unfold m b; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have ht : |e+A*cos y| ≤ e+|A| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg he]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    linarith only [mul_le_mul_of_nonneg_left ((sine_lip _ _).trans hy) (abs_nonneg A),
      mul_le_mul hc ht (abs_nonneg _) hh]
  have hb : |b| ≤ |A| := by
    unfold b
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have h1 := (angle_lip _ _).trans hd
  have h2 := (interaction b χ).trans (mul_le_mul hb hc (abs_nonneg _) (abs_nonneg A))
  rw [show residual A e x y χ =
      (arctan m-arctan (b+χ)) + (arctan (b+χ)-arctan b-arctan χ) by
    change arctan m-arctan χ-arctan b = _
    ring]
  apply (abs_add_le _ _).trans
  linarith only [h1,h2,mul_le_mul_of_nonneg_right (amplitude he ha) hh]

end ModularTime.Gowdy.Typical
