import Formal.ClockFiniteDialClock

/-!
Two gaps together bound the span more strongly than the smallest
gap on its own for the present spectrum. After centering any proposed
time window, the two cosine averages must both be zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] {E : I → ℝ} {a : ℝ} (R : Rule E a A)

open Real
namespace Rule

theorem centered {i j : I} (h : i ≠ j) (m : ℝ) :
    ∑ k, R.prob k * cos (|a*(E i-E j)| * |R.time k-m|) = 0 := by
  let c := a*(E i-E j)
  have g : ∑ k, (R.prob k:ℂ) * rotation c (R.time k-m) = 0 := by
    simp only [sub_eq_add_neg,rotation_add,← mul_assoc,← sum_mul]
    exact (congrArg (· * rotation c (-m)) (R.zero i j h)).trans (zero_mul _)
  have t := congrArg Complex.re g
  simpa only [← abs_mul,cos_abs,c,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,rotation,Complex.exp_ofReal_mul_I_re,Complex.zero_re] using t

end Rule

theorem cosine_gap {x y u : ℝ} (p : 0 < x) (q : x < y) (g : 0 < u)
    (e : (x+y)*u < 2*π) : cos (y*u) < cos (x*u) := by
  have m := mul_lt_mul_of_pos_right q g
  have d : 0 < x*u := mul_pos p g
  have r := sin_pos_of_pos_of_lt_pi (x:=(y*u+x*u)/2) (by linarith) (by linarith)
  have s := sin_pos_of_pos_of_lt_pi (x:=(y*u-x*u)/2) (by linarith) (by linarith)
  apply sub_neg.mp
  rw [cos_sub_cos]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) r) s

end ClockNetwork.FiniteDial
