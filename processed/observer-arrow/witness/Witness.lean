import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace ObserverWitness

/-- p and q are square roots of the two conditional probability laws of
    individual operation labels. u is the reported sign. -/
theorem row (p q u d f : ℝ) (hu : u^2 = 1) :
    2*(d*(u*(p^2-q^2)) + 2*f*(p*q)) ≤ (1+d^2+f^2)*(p^2+q^2) := by
  have h : (p-d*u*p-f*q)^2+(q+d*u*q-f*p)^2 =
      (1+d^2*u^2+f^2)*(p^2+q^2)-2*(d*(u*(p^2-q^2))+2*f*(p*q)) := by ring
  rw [hu] at h
  nlinarith only [h,sq_nonneg (p-d*u*p-f*q),sq_nonneg (q+d*u*q-f*p)]

theorem fidelity {I : Type} [Fintype I] (p q u : I → ℝ) (d f : ℝ)
    (hu : ∀ i, u i ^2 = 1) (hp : ∑ i, (p i)^2 = 1)
    (hq : ∑ i, (q i)^2 = 1)
    (hd : ∑ i, u i*((p i)^2-(q i)^2) = 2*d)
    (hf : ∑ i, p i*q i = f) : d^2+f^2 ≤ 1 := by
  have h := sum_le_sum (s := univ) (fun i _ => row (p i) (q i) (u i) d f (hu i))
  simp only [← mul_sum, sum_add_distrib, hp,hq,hd,hf] at h
  linarith

theorem cost (w d f c v r : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) (disk : d^2+f^2 ≤ 1)
    (contrast : c ≤ f) (visibility : v ≤ 1)
    (r0 : 0 ≤ r) (res : r^2 = 1-d^2) :
    w*(1-r)/2 ≤ (1-(w*c+(1-w)*v))/2 := by
  have h : f ≤ r := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (contrast.trans h) w0,
    mul_le_mul_of_nonneg_left visibility (sub_nonneg.mpr w1)]

theorem weak (x y : ℝ) (unit : x^2+y^2=1) :
    (x^2-y^2)^2 + (2*x*y)^2 = 1 := by
  calc
    _ = (x^2+y^2)^2 := by ring
    _ = 1 := by rw [unit,one_pow]

theorem wireCost (J k D : ℝ) (nz : D ≠ 0) (sq : D^2=J^4+J^2*k^2+k^4) :
    1-(J^2/D)^2 = k^2*(J^2+k^2)/D^2 := by
  field_simp
  linarith

theorem optimizer (J k D h : ℝ) (nz : h ≠ 0) (sq : h^2=J^2+k^2) :
    (J*(J*k/D)+k*(k^2/D))/h = k*h/D := by
  rw [div_eq_iff nz]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div]
  congr 1
  nlinarith only [congrArg (fun x => k*x) sq]

/-- An anisotropic cut leaves only a possible pair of Y coefficients.
    The coercivity identity covers either sign of the polarity by negating y. -/
theorem rigid (J k x y : ℝ) (p : 0 ≤ J) (q : 0 ≤ k) :
    (J-k)^2*(x^2+y^2) ≤ (J*x-k*y)^2+(J*y-k*x)^2 := by
  nlinarith only [mul_nonneg (mul_nonneg p q) (sq_nonneg (x-y))]

theorem eliminate (J k x y : ℝ) (p : 0 ≤ J) (q : 0 ≤ k)
    (diff : J ≠ k) (left : J*x-k*y=0) (right : J*y-k*x=0) :
    x=0 ∧ y=0 := by
  have h := rigid J k x y p q
  rw [left,right] at h
  have u : x^2+y^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))
    linarith
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem exampleScore : (1:ℝ)-16^2/273=17/273 ∧
    (1+(16:ℝ)^2/273)/2=529/546 := by norm_num

#print axioms row
#print axioms fidelity
#print axioms cost
#print axioms weak
#print axioms wireCost
#print axioms optimizer
#print axioms rigid
#print axioms eliminate
#print axioms exampleScore
end ObserverWitness
