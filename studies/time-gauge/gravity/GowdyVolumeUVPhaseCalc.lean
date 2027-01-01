import GowdyVolumeUVPhaseGrowth

/-! # Removing the two leading oscillatory terms

Write d = i w exp(t) and q = i exp(-t) / (2 w), so d q = -1/2.
The corrected variables keep their exact first-order equations.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set Complex
open scoped Topology InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

namespace Phase

def d (w t : ℝ) : ℂ := I * (w:ℂ) * (Real.exp t:ℂ)
def q (w t : ℝ) : ℂ := I * (Real.exp (-t):ℂ) / (2 * (w:ℂ))
def turn (w a t : ℝ) : ℂ := Complex.exp (I * (theta w a t:ℂ))

variable {w a b T : ℝ}

theorem d_q (hw : w ≠ 0) (t : ℝ) : d w t * q w t = -(1:ℂ)/2 := by
  have hn : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have he : (Real.exp t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  rw [d, q, Real.exp_neg, Complex.ofReal_inv]
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem d_derivative (w t : ℝ) : HasDerivAt (d w) (d w t) t :=
  (Real.hasDerivAt_exp t).ofReal_comp.const_mul (I * (w:ℂ))

theorem q_derivative (w t : ℝ) : HasDerivAt (q w) (-q w t) t := by
  have h : HasDerivAt (fun b : ℝ => Real.exp (-b)) (-Real.exp (-t)) t := by
    exact (hasDerivAt_id' t).neg.exp.congr_deriv (by simp)
  exact ((h.ofReal_comp.const_mul I).div_const (2*(w:ℂ))).congr_deriv
    (by rw [q, Complex.ofReal_neg]; ring)

theorem turn_derivative (w a t : ℝ) :
    HasDerivAt (turn w a) (turn w a t * (q w t / 2)) t := by
  have h : HasDerivAt (fun b : ℝ => Real.exp (-b)) (-Real.exp (-t)) t := by
    exact (hasDerivAt_id' t).neg.exp.congr_deriv (by simp)
  have hθ : HasDerivAt (theta w a) (Real.exp (-t)/(4*w)) t :=
    ((h.const_sub (Real.exp (-a))).div_const (4*w)).congr_deriv (by rw [neg_neg])
  refine (hθ.ofReal_comp.const_mul I).cexp.congr_deriv ?_
  rw [turn, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem exp_d_norm (w t : ℝ) : ‖Complex.exp (d w t)‖ = 1 := by
  rw [show d w t = ((w * Real.exp t:ℝ):ℂ) * I by rw [d, Complex.ofReal_mul]; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem turn_norm (w a t : ℝ) : ‖turn w a t‖ = 1 := by
  rw [turn, mul_comm I]
  exact Complex.norm_exp_ofReal_mul_I _

theorem turn_initial (w a : ℝ) : turn w a a = 1 := by
  simp [turn, theta]

theorem q_bound (w : ℝ) (hb : |b| ≤ T) : ‖q w b‖ ≤ Real.exp T / |w| := by
  rw [q, norm_div, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_of_nonneg (Real.exp_pos _).le, one_mul, norm_two_c, Complex.norm_real,
    Real.norm_eq_abs, ← div_div]
  exact div_le_div_of_nonneg_right ((half_le_self (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans hb))) (abs_nonneg _)

variable (p : Pair w a)

def fast (p : Pair w a) (t : ℝ) := Complex.exp (d w t) * (p.v t + q w t * p.u t)
def slow (p : Pair w a) (t : ℝ) := turn w a t * (p.u t - q w t * p.v t)

theorem fast_derivative (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fast p) (Complex.exp (d w t) * (q w t * (p.v t / 2 - p.u t))) t := by
  have hv : HasDerivAt p.v (p.u t / 2 - d w t * p.v t) t := p.dv t
  refine ((d_derivative w t).cexp.mul
    (hv.add ((q_derivative w t).mul (p.du t)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  linear_combination Complex.exp (d w t) * p.u t * d_q hw t

theorem slow_derivative (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (slow p) (turn w a t * (q w t * p.v t * (1 - q w t / 2))) t := by
  have hv : HasDerivAt p.v (p.u t / 2 - d w t * p.v t) t := p.dv t
  refine ((turn_derivative w a t).mul
    ((p.du t).sub ((q_derivative w t).mul hv))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  linear_combination turn w a t * p.v t * d_q hw t

#print axioms d
#print axioms q
#print axioms turn
#print axioms d_q
#print axioms d_derivative
#print axioms q_derivative
#print axioms turn_derivative
#print axioms exp_d_norm
#print axioms turn_norm
#print axioms turn_initial
#print axioms q_bound
#print axioms fast
#print axioms slow
#print axioms fast_derivative
#print axioms slow_derivative

end Phase
end ADM.Gowdy.VolumeUV
