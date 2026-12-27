import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace TagTest
variable {K : Type} [Fintype K]

/-- Twice the determinant of a weighted sum of rank-one tests. -/
theorem determinant (w x y : K → ℝ) :
    2*((∑ k, w k*x k^2)*(∑ k, w k*y k^2)-(∑ k, w k*x k*y k)^2) =
    ∑ k, ∑ j, w k*w j*(x k*y j-y k*x j)^2 := by
  have a : 2*((∑ k, w k*x k^2)*(∑ k, w k*y k^2)-(∑ k, w k*x k*y k)^2) =
      (∑ k, w k*x k^2)*(∑ k, w k*y k^2) +
      (∑ k, w k*y k^2)*(∑ k, w k*x k^2) -
      (∑ k, 2*w k*x k*y k)*(∑ k, w k*x k*y k) := by
    have b : (∑ k, 2*w k*x k*y k) = 2*(∑ k, w k*x k*y k) := by
      rw [mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    rw [b]
    ring
  rw [a, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun j _ => by ring)

theorem minor (s t x y c d a b : ℝ) (hc : c^2 ≤ 1) (hd : d^2 ≤ 1)
    (u : c*s = 1-a) (v : c*t = a) (i : d*x = 1-b) (j : d*y = b) :
    (a-b)^2 ≤ (s*y-t*x)^2 := by
  have p : (c*d)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by simpa using hd)
  have m : a-b = -(c*d)*(s*y-t*x) := by
    calc
      a-b = a*(1-b)-(1-a)*b := by ring
      _ = (c*t)*(d*x)-(c*s)*(d*y) := by rw [u,v,i,j]
      _ = _ := by ring
  rw [m, mul_pow, neg_sq]
  simpa using mul_le_mul_of_nonneg_right p (sq_nonneg (s*y-t*x))

theorem variance_lower (w a x y : K → ℝ) (nn : ∀ k, 0 ≤ w k)
    (h : ∀ k j, (a k-a j)^2 ≤ (x k*y j-y k*x j)^2) :
    (∑ k, ∑ j, w k*w j*(a k-a j)^2) ≤
    2*((∑ k, w k*x k^2)*(∑ k, w k*y k^2)-(∑ k, w k*x k*y k)^2) := by
  rw [determinant]
  refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (h k j) (mul_nonneg (nn k) (nn j))

/-- The gap-vector contribution in the selected half of the sample
    is bounded in magnitude by sqrt(2) times its unoccupied-side mass. -/
theorem half (a b x y : ℝ) (hab : a+b=1)
    (hx : (a^2+b^2)*x=b^2) (hy : (a^2+b^2)*y=a*b) :
    x^2+y^2 ≤ 2*b^2 := by
  have q : 1 ≤ 2*(a^2+b^2) := by
    nlinarith [sq_nonneg (a-b),congrArg (fun z : ℝ => z^2) hab]
  have pos : 0 < a^2+b^2 := by linarith
  have id : (a^2+b^2)^2*(x^2+y^2) = (a^2+b^2)*b^2 := by
    calc
      _ = ((a^2+b^2)*x)^2+((a^2+b^2)*y)^2 := by ring
      _ = _ := by rw [hx,hy]; ring
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [id]
  have h := mul_le_mul_of_nonneg_right q (mul_nonneg pos.le (sq_nonneg b))
  linarith only [h]

theorem paired (u v x y b d : ℝ) (h : 0 ≤ b) (j : 0 ≤ d)
    (p : u^2 + v^2 ≤ 2*b^2) (q : x^2 + y^2 ≤ 2*d^2) :
    u*x+v*y ≤ 2*b*d := by
  have hp := mul_le_mul p q (add_nonneg (sq_nonneg x) (sq_nonneg y))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg b))
  have hg : (u*x+v*y)^2 ≤ (2*b*d)^2 := by
    nlinarith only [hp, sq_nonneg (u*y-v*x)]
  have z : 0 ≤ 2*b*d := mul_nonneg (mul_nonneg (by norm_num) h) j
  by_contra! bad
  nlinarith only [hg,mul_pos (sub_pos.mpr bad)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt z bad) z)]

/-- Average the preceding vector bound via pairwise Cauchy. -/
theorem gap_limit (w b x y : K → ℝ) (nn : ∀ k, 0 ≤ w k)
    (mean : ∑ k, w k*b k = 1/3)
    (h : ∀ k j, x k*x j+y k*y j ≤ 2*b k*b j) :
    (∑ k, w k*x k)^2 + (∑ k, w k*y k)^2 ≤ 2/9 := by
  calc
    _ ≤ (∑ k, w k*b k)*(∑ k, w k*b k) + (∑ k, w k*b k)*(∑ k, w k*b k) := by
      rw [sq, sq, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have m := mul_le_mul_of_nonneg_left (h k j) (mul_nonneg (nn k) (nn j))
      linarith only [m]
    _ = _ := by rw [mean]; norm_num

theorem attainable :
    ((1:ℝ)/2-1/6)^2 + (1/3:ℝ)^2 = 2/9 := by norm_num

#print axioms determinant
#print axioms minor
#print axioms variance_lower
#print axioms half
#print axioms paired
#print axioms gap_limit
#print axioms attainable
end TagTest
