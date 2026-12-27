import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ClockBridge

/-- Gamma is the transverse loss. This is the algebra following the
    series comparison for artanh(r)/r and its tangent bound at z. -/
theorem explicit (x z d a y : ℝ)
    (hz : 0 ≤ z) (bound : z < 1)
    (series : y + x*d^2/3 ≤ a)
    (tangent : (a-y)*(1-z^2) ≤ z-x) :
    z*(1-z^2)*d^2 / (3+(1-z^2)*d^2) ≤ z-x := by
  have h : 0 ≤ 1-z^2 := by nlinarith
  have k := mul_le_mul_of_nonneg_right series h
  apply (div_le_iff₀ (show 0 < 3+(1-z^2)*d^2 by
    linarith [mul_nonneg h (sq_nonneg d)])).mpr
  nlinarith only [k,tangent]

theorem trace (d s v : ℝ) (nonneg : 0 ≤ v)
    (lower : 4*d^2 ≤ s) (upper : s ≤ 2*v*d) : 2*d ≤ v := by
  by_contra! h
  nlinarith [mul_pos (show 0 < d by linarith) (sub_pos.mpr h)]

theorem margin (scores first second first' second' v : ℝ)
    (gap : scores ≤ first-second)
    (h : |first'-first| ≤ v/2) (k : |second'-second| ≤ v/2) :
    scores-v ≤ first'-second' := by
  rw [abs_le] at h k
  linarith

/-- A path product occurs in every permutation of its edges in a
    nonnegative exponential expansion. -/
theorem path (f g : ℕ → ℝ) (n : ℕ)
    (hg : ∀ i, 0 ≤ g i)
    (step : ∀ i < n, f i * g i ≤ f (i+1)) :
    f 0 * (∏ i ∈ Finset.range n, g i) ≤ f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (ih (fun i hi => step i (by omega))) (hg m))
      (step m (by omega))

theorem conditional (pp pm mp mm : ℝ) (norm : pp+pm+mp+mm=1)
    (flip : pp=mm) (opp : pm=mp) :
    (2*pp - 2*mp = pp+mm-pm-mp) ∧
    (2*pp - 2*pm = pp+mm-pm-mp) ∧ (pp+pm=1/2) := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms explicit
#print axioms trace
#print axioms margin
#print axioms path
#print axioms conditional
end ClockBridge
