import Formal.ClockToleranceEntries

/-!
Elementary complex inequalities for column sums and
two real coefficients. The switch factors have norm at
most one, including on the invalid words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

theorem sum_bound {K : Type} (s : Finset K) (f : K → ℂ) :
    Complex.normSq (∑ i ∈ s, f i) ≤ (s.card:ℝ) * ∑ i ∈ s, Complex.normSq (f i) := by
  have a := avg_square s (fun i => (f i).re)
  have b := avg_square s (fun i => (f i).im)
  simp only [Complex.normSq_apply,Complex.re_sum,Complex.im_sum,sum_add_distrib,← pow_two]
  rw [mul_add]
  exact add_le_add a b

theorem two_bound (x y : ℝ) (u v : ℂ) :
    Complex.normSq ((x:ℂ)*u-(y:ℂ)*v) ≤ disk x y * (Complex.normSq u + Complex.normSq v) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,disk]
  linear_combination sq_nonneg (x*v.re + y*u.re) + sq_nonneg (x*v.im + y*u.im)

variable {a b : ℂ} (u v : ℂ) (h : Complex.normSq a ≤ 1) (k : Complex.normSq b ≤ 1)
include h in
theorem drop : Complex.normSq (a*u) ≤ Complex.normSq u := by
  rw [map_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) h

include h k in
theorem pair_bound :
    Complex.normSq (a*u+b*v) ≤ 2*(Complex.normSq u + Complex.normSq v) := by
  have j := two_bound 1 (-1) (a*u) (b*v)
  simp only [disk,Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul,sub_neg_eq_add] at j
  norm_num only at j
  exact j.trans (mul_le_mul_of_nonneg_left (add_le_add (drop u h) (drop v k))
    (by norm_num : (0:ℝ) ≤ 2))

include h k in
theorem switched (x y : ℝ) :
    Complex.normSq ((x:ℂ)*(a*u)-(y:ℂ)*(b*v)) ≤
      disk x y * (Complex.normSq u + Complex.normSq v) :=
  (two_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (drop u h) (drop v k))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end ClockNetwork.Tolerance
