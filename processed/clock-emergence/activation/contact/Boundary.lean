import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open Finset
namespace ContactBoundary
variable {A : Type} [Ring A] {J : Type} [Fintype J]

/-- Expansion of the completely positive map's square defect.
    L j represents the adjoint of K j. -/
theorem defect (K L : J → A) (B : A)
    (unital : ∑ j, L j * K j = 1)
    (fix : ∑ j, L j * B * K j = B) :
    ∑ j, (L j * B - B * L j) * (B * K j - K j * B)
      = (∑ j, L j * B^2 * K j) - B^2 := by
  have h (l k : A) :
      (l*B-B*l)*(B*k-k*B) =
       l*B^2*k - l*B*k*B - B*(l*B*k) + B*(l*k)*B := by
    simp only [sq, sub_mul, mul_sub, mul_assoc]
    abel
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      ← sum_mul, ← mul_sum, fix, unital, mul_one, sq]
  abel

/-- If K commutes with B on the support, conjugating the fixed density
    by B produces another fixed positive operator. -/
theorem enlarge (K L : J → A) (B R : A)
    (fixedR : ∑ j, K j * R * L j = R)
    (left : ∀ j, K j * B * R = B * K j * R)
    (right : ∀ j, R * B * L j = R * L j * B) :
    ∑ j, K j * (B * R * B) * L j = B * R * B := by
  have h (j : J) : K j * (B * R * B) * L j = B * (K j * R * L j) * B := by
    rw [← mul_assoc, ← mul_assoc, left]
    simp only [← mul_assoc] at *
    have t := congrArg (fun x => B * K j * x) (right j)
    simp only [← mul_assoc] at t
    exact t
  simp_rw [h]
  rw [← sum_mul, ← mul_sum, fixedR]

/-- A projection commuting with all compressed observables has no
    cross-block matrix elements on the untouched factor. -/
theorem blocks (P B : A) (idem : P * P = P) (comm : P * B = B * P) :
    P * B * (1-P) = 0 ∧ (1-P) * B * P = 0 := by
  constructor
  · rw [comm, mul_assoc, mul_sub, mul_one, idem, sub_self, mul_zero]
  · rw [mul_assoc, ← comm, ← mul_assoc, sub_mul, one_mul, idem, sub_self, zero_mul]

/-- In the star formula the only off-diagonal coupling is via the
    central row. Any relation among its blocks supplies a decoupled mode. -/
theorem star (B : A) (C : J → A) (w : J → A)
    (h : ∑ j, C j * w j = 0) (center : A) (q : J → A) (x : A) :
    B*center + (∑ j, C j * (q j + w j*x)) =
      B*center + (∑ j, C j * q j) := by
  simp_rw [mul_add, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, h, zero_mul, add_zero]

#print axioms defect
#print axioms enlarge
#print axioms blocks
#print axioms star
end ContactBoundary
