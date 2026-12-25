import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace Reach

/-- Carrier-blind probability for a single cut, with a budget on
    the change of mass assigned to its heavier side. -/
theorem population (p r t : ℝ) (major : 1/2 ≤ p)
    (upper : r ≤ p+t) :
    p*r + (1-p)*(1-r) ≤ p^2 + (1-p)^2 + (2*p-1)*t := by
  have h : 0 ≤ 2*p-1 := by linarith
  nlinarith only [mul_nonneg h (sub_nonneg.mpr upper)]

theorem saturated (p t : ℝ) :
    p*(p+t) + (1-p)*(1-(p+t)) = p^2 + (1-p)^2 + (2*p-1)*t := by ring

theorem ceiling (p r : ℝ) (major : 1/2 ≤ p) (one : r ≤ 1) :
    p*r+(1-p)*(1-r) ≤ p := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr one) (show 0 ≤ 2*p-1 by linarith)]

/-- For a normalized two-component amplitude, its mass in an ideal
    output subspace with overlap squared p is at most p. -/
theorem gram (p : ℝ) (major : 1/2 ≤ p)
    (u v : ℝ) (normalized : u^2 + v^2 ≤ 1) :
    p*u^2 + (1-p)*v^2 ≤ p := by
  have h : 0 ≤ p := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left normalized h,
    mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sq_nonneg v)]

/-- Compression identity allowing the same observable to distinguish
    every state supported in the first subspace from every state in the other. -/
theorem difference {A : Type} [Ring A] (P B : A) (hP : P*P=P) (hB : B*B=B) :
    P*(P-B)^2 = P-P*B*P ∧ P*(P-B)*P = P-P*B*P := by
  constructor
  · rw [sq, ← mul_assoc, mul_sub P P B, hP, mul_sub, sub_mul, hP, sub_mul,
        mul_assoc P B B, hB, sub_self, sub_zero]
  · rw [mul_sub, hP, sub_mul, hP]

/-- Restrict a positive function of the squared difference to the first
    subspace. Every contribution of a unit vector has eigenvalue at least z. -/
theorem spectral_bound {I : Type} [Fintype I] (w x : I → ℝ) (z : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (gap : ∀ i, z^2 ≤ x i ^2) :
    z ≤ ∑ i, w i * x i := by
  have h : z = ∑ i, w i*z := by rw [← sum_mul, hn, one_mul]
  calc
    z = _ := h
    _ ≤ _ := by
      refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
      nlinarith [hx i,gap i]

#print axioms difference
#print axioms spectral_bound
#print axioms population
#print axioms saturated
#print axioms ceiling
#print axioms gram
end Reach
