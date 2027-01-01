import ConeInjectBalance

/-! # Algebraic estimates uniform in the smoothing scale -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

private theorem wedge_weight {z y a b : ℂ} {X Y C d : ℝ}
    (hd : 0 ≤ d) (hz : ‖z‖ ≤ 500*X) (hy : ‖y‖ ≤ 500*Y)
    (ha : d*‖a‖ ≤ C*X) (hb : d*‖b‖ ≤ C*Y) :
    d*‖wedge z y a b‖ ≤ 1000*C*(X*Y) := by
  have e₁ := mul_le_mul hz hb (mul_nonneg hd (norm_nonneg _)) ((norm_nonneg _).trans hz)
  have e₂ := mul_le_mul ha hy (norm_nonneg _) ((mul_nonneg hd (norm_nonneg _)).trans ha)
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd).trans
  rw [norm_mul, norm_mul, norm_star, norm_star]
  linarith only [e₁,e₂]

theorem row_bound {a b : Field} {X Y C : ℝ} {t x : ℝ} (hh : 0 < h)
    (hx : x ∈ Icc (-h⁻¹) h⁻¹)
    (hz : ‖f (t,x)‖ ≤ 500*X) (hy : ‖g (t,x)‖ ≤ 500*Y)
    (ha : ‖a (t,x)‖ ≤ C*X) (hb : ‖b (t,x)‖ ≤ C*Y) :
    ‖row h f g a b (t,x)‖ ≤ 1000*C*(X*Y) := by
  rw [row, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (cut_le hh hx) (norm_nonneg _)).trans
  exact wedge_weight zero_le_one hz hy (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb)

def errorRate (v B : ℝ) := 500000*B + 1000000*v^2

theorem balance_bound (hf : Solves v U f) (hg : Solves v U g) (hh : 0 < h)
    {B t x : ℝ} (hx : x ∈ Icc (-h⁻¹) h⁻¹)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, |U (t,x)-U (t,x+h*r)| ≤ B) :
    ‖bulk h f g (t,x) - divergence v h f g (t,x)‖ ≤
      errorRate v B * (size h f (t,x) * size h g (t,x)) := by
  have ef := S_size hf.smooth.continuous h (t,x)
  have eg := S_size hg.smooth.continuous h (t,x)
  have e := wedge_weight hh.le ef eg (S_dx_size hf.smooth hh (t,x)) (S_dx_size hg.smooth hh (t,x))
  rw [balance_eq v U]
  apply (norm_sub_le _ _).trans
  have h₁ := row_bound (f := S h f) (g := S h g) (a := defect v U h f) (b := defect v U h g)
    hh hx ef eg (defect_size hf h (t,x) hd) (defect_size hg h (t,x) hd)
  have h₂ := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*v^2 by positivity)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cut'_le hh hx) (sq_nonneg v)) (norm_nonneg _))).trans
  unfold errorRate
  linarith only [h₂]

#print axioms row_bound
#print axioms balance_bound
end ADM.Cone.KG.Observe.Smooth
