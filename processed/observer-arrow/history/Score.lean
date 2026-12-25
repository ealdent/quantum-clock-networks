import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace HistoryScore
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G]

def shift (s : G) : G ≃ G where
  toFun x := x+s
  invFun x := x-s
  left_inv := fun x => add_sub_cancel_right x s
  right_inv := fun x => sub_add_cancel x s

theorem translate (f : G → ℝ) (z : G) : (∑ x, f (x+z)) = ∑ x, f x :=
  Equiv.sum_comp (shift z) f

theorem character (f : G → ℝ) (mult : ∀ x y, f (x+y) = f x * f y)
    (z : G) (hz : f z ≠ 1) : ∑ x, f x = 0 := by
  have h := translate f z
  simp_rw [mult, ← sum_mul] at h
  exact (mul_eq_zero.mp (show (∑ x, f x)*(f z-1)=0 by rw [mul_sub,h,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr hz)

theorem squareSum (f : G → ℝ) :
    (∑ x, f x)^2 = ∑ z, ∑ x, f x * f (x+z) := by
  rw [sq, sum_mul, sum_comm (f := fun z x => f x * f (x+z))]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  simp_rw [add_comm x]
  rw [translate]

/- For a sign with a bilinear polar form, the entire score is a sum
    over the radical. No enumeration of projectors is needed. -/
open Classical in
theorem radical (f : G → ℝ) (b : G → G → ℝ)
    (unit : ∀ x, f x ^ 2 = 1)
    (law : ∀ x z, f (x+z) = f x * f z * b z x)
    (bilin : ∀ z x y, b z (x+y) = b z x * b z y) :
    (∑ x, f x)^2 = (Fintype.card G : ℝ) *
      (∑ z, if (∀ x, b z x = 1) then f z else 0) := by
  classical
  rw [squareSum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h : ∀ x, f x * f (x+z) = f z * b z x := by
    intro x
    rw [law, ← mul_assoc, ← mul_assoc, ← sq, unit, one_mul]
  simp_rw [h, ← mul_sum]
  split
  next hh => simp [hh, mul_comm]
  next hh =>
    obtain ⟨x,hx⟩ := not_forall.mp hh
    rw [character (b z) (bilin z) x hx, mul_zero, mul_zero]

/-- One inverted edge gives destructive interference on every translated
    four-point cell, bounding the squared match by one quarter. -/
theorem four (a b c d : ℝ) (u : a^2 = 1) (v : b^2 = 1)
    (w : c^2 = 1) (t : d^2 = 1) (cross : a*d = -(b*c)) :
    |a+b+c+d| = 2 := by
  have x : a*b = -c*d := by
    calc
      _ = a*b*c^2 := by rw [w,mul_one]
      _ = a*c*(b*c) := by ring
      _ = -(a^2)*c*d := by rw [← neg_eq_iff_eq_neg.mpr cross]; ring
      _ = _ := by rw [u]; ring
  have y : a*c = -b*d := by
    calc
      _ = a*c*b^2 := by rw [v,mul_one]
      _ = a*b*(b*c) := by ring
      _ = -(a^2)*b*d := by rw [← neg_eq_iff_eq_neg.mpr cross]; ring
      _ = _ := by rw [u]; ring
  have h : (a+b+c+d)^2 = 4 := by nlinarith
  nlinarith [sq_abs (a+b+c+d), abs_nonneg (a+b+c+d)]

theorem quarter (f : G → ℝ) (i j : G) (unit : ∀ x, f x ^ 2 = 1)
    (edge : ∀ x, f x * f (x+(i+j)) = -(f (x+i)*f (x+j))) :
    4*(∑ x, f x)^2 ≤ (Fintype.card G : ℝ)^2 := by
  have h := abs_sum_le_sum_abs (fun x => f x+f (x+i)+f (x+j)+f (x+(i+j))) univ
  have point : ∀ x, |f x+f (x+i)+f (x+j)+f (x+(i+j))| = 2 :=
    fun x => four _ _ _ _ (unit x) (unit _) (unit _) (unit _) (edge x)
  simp_rw [point, sum_add_distrib, translate] at h
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have k := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  nlinarith only [k]

/-- Positive thermal weights give a strict loss when an index is
    excluded by the polar form. -/
theorem loss {I : Type} [Fintype I] (w g : I → ℝ) (h : ∀ i, g i ≤ w i)
    (i : I) (hi : g i = 0) : (∑ j, g j) + w i ≤ ∑ j, w j := by
  classical
  have a := single_le_sum (f := fun j => w j - g j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)
  change w i - g i ≤ ∑ j, (w j - g j) at a
  rw [hi, sum_sub_distrib] at a
  linarith

#print axioms translate
#print axioms character
#print axioms squareSum
#print axioms radical
#print axioms four
#print axioms quarter
#print axioms loss
end HistoryScore
