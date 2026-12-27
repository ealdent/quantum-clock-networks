import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace HiddenDial

/-- A scalar anticommutation bound. For a and b equal to the two
    observable means, the premise is the squared test in their own direction. -/
theorem sphere (a b c : ℝ)
    (test : ∀ x y z : ℝ, (x*a+y*b+z*c)^2 ≤ x^2+y^2+z^2) :
    a^2+b^2+c^2 ≤ 1 := by
  have h := test a b c
  simp only [← pow_two] at h
  nlinarith

theorem cost (s y z t : ℝ) (bound : (2*s-1)^2+y^2+z^2 ≤ 1)
    (ht : t^2=1-y^2-z^2) : 2*s-1 ≤ |t| := by
  by_contra! h
  nlinarith [sq_abs t,abs_nonneg t]

/-- A sharp nonzero transverse component requires both a pure
    source block and a rank-one effect. u,v are off-diagonal magnitudes,
    A,B the products of the corresponding diagonal entries. -/
theorem certify (u v A B : ℝ)
    (ha : u^2 ≤ A) (hb : v^2 ≤ B)
    (strict : 0 < (u*v)^2) (sat : (u*v)^2=A*B) :
    u^2=A ∧ v^2=B := by
  rw [mul_pow] at strict sat
  have hv : 0 < v^2 := lt_of_le_of_ne (sq_nonneg v) (by
    intro e; rw [← e,mul_zero] at strict; exact (lt_irrefl _ strict))
  have hu : 0 < A := lt_of_le_of_ne (le_trans (sq_nonneg u) ha) (by
    intro e; rw [sat,← e,zero_mul] at strict; exact (lt_irrefl _ strict))
  have t := mul_le_mul_of_nonneg_right ha hv.le
  have q := mul_le_mul_of_nonneg_left hb hu.le
  exact ⟨mul_right_cancel₀ hv.ne' (by linarith),mul_left_cancel₀ hu.ne' (by linarith)⟩

/- Squared length of the weighted coordinate sum obtained from
     the unordered Gram table, with arbitrary real signed weights. -/
variable {I : Type} [Fintype I]
theorem gram (x y w : I → ℝ) :
    (∑ i, w i*x i)^2+(∑ i, w i*y i)^2 =
    ∑ i, ∑ j, w i*w j*(x i*x j+y i*y j) := by
  rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

/-- Every choice of a horizontal axis is dominated by one signed Gram sum.
    The signs are generated from the x coordinates, not supplied in advance. -/
theorem signs (x y p : I → ℝ) :
    ∃ e : I → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      (∑ i, p i*|x i|)^2 ≤
      ∑ i, ∑ j, (p i*e i)*(p j*e j)*(x i*x j + y i*y j) := by
  let e : I → ℝ := fun i => if 0 ≤ x i then 1 else -1
  refine ⟨e,fun i => by unfold e; split <;> simp, ?_⟩
  rw [← gram x y (fun i => p i*e i)]
  have eq : ∑ i, p i*|x i| = ∑ i, p i*e i*x i := by
    refine sum_congr rfl fun i _ => ?_
    unfold e
    split
    · rename_i h
      rw [abs_of_nonneg h]; ring
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]; ring
  rw [eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem aggregate (p s x : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (limit : ∀ i, 2*s i - 1 ≤ |x i|) :
    2*(∑ i, p i*s i)-1 ≤ ∑ i, p i*|x i| := by
  have h : (∑ i, (2*(p i*s i) - p i)) ≤ ∑ i, p i*|x i| := by
    refine sum_le_sum fun i _ => ?_
    have t := mul_le_mul_of_nonneg_left (limit i) (nn i)
    linarith
  rw [sum_sub_distrib, ← mul_sum,norm] at h
  exact h

/-- At a trine, changing the signs of arbitrary directions in the
    weighted sum yields squared norm either 0 or 4/9. -/
theorem trine (a b c : ℝ) (ha : a=1 ∨ a= -1)
    (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    (a^2+b^2+c^2-a*b-a*c-b*c)/9 ≤ 4/9 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num

theorem trine_cost (s : ℝ) (h : (2*s-1)^2 ≤ 4/9) :
    1/6 ≤ 1-s := by nlinarith

/-- x coordinates 1,-1/2,-1/2 with optimal retention at each. -/
theorem trine_attains :
    (1:ℝ) - (1 + (1+1/2)/2 + (1+1/2)/2)/3 = 1/6 := by norm_num

#print axioms sphere
#print axioms cost
#print axioms certify
#print axioms gram
#print axioms signs
#print axioms aggregate
#print axioms trine
#print axioms trine_cost
#print axioms trine_attains
end HiddenDial
