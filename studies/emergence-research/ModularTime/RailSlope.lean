import ModularTime.RailTwo

noncomputable section
namespace ModularTime.Transport
open Filter Topology

open Real

def initial (a t : ℝ) : ℂ := ((1+cos t)/2:ℝ) - Complex.I*(a*sin t/2:ℝ)

def changeAt (l a t : ℝ) : ℂ :=
   l*(-Complex.I*a*initial a t - ((1-a^2)*sin t/2:ℝ))

theorem derivative_cross (l a t : ℝ) :
    cross (initial a t) (changeAt l a t) = -l*a*(1+cos t)/2 := by
  simp only [cross,changeAt,initial,Complex.mul_im,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination -l*a/4 * Real.sin_sq_add_cos_sq t

theorem get_value {K : ℝ → ℂ} {B : ℝ → ℝ} {l a t : ℝ}
    (init : K 0=initial a t) (diff : HasDerivAt K (changeAt l a t) 0)
    (hl : l≠0) (ha : a≠0) (ht : cos t ≠ -1)
    (g : HasDerivAt B 0 0) (z : B 0=0)
    (w : ∀ᶠ q in 𝓝[>] (0:ℝ), B q≠0 ∧ B (2*q)≠0) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      table K B q x = table K B q y → table K B (2*q) x = table K B (2*q) y → x=y := by
  apply two_readings diff _ g z w
  rw [init,derivative_cross]
  have e : 1+cos t≠0 := fun h => ht (by linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl) ha) e) (by norm_num)

/-- A single real interference setting gives the unknown boundary norm. -/
theorem overlap {x y a : ℝ} {K : ℂ} (nz : a≠0)
    (p : 0<K.re + a*x) (q : 0<K.re + a*y)
    (h : ‖K+(a:ℂ)*(x:ℂ)‖^2 = ‖K+(a:ℂ)*(y:ℂ)‖^2) : x=y := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,add_zero,sub_zero,add_left_inj] at h
  have k : K.re+a*x=K.re+a*y := by nlinarith
  exact mul_left_cancel₀ nz (add_left_cancel k)

end ModularTime.Transport

