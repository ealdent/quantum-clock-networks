import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace ClockLeak

/-- The side probability changes no faster than the normalized two-component
    direction of the nearest coherent edit. -/
theorem chord (x y u v c d a b : ℝ)
    (C : c^2 ≤ 1) (D : d^2 ≤ 1)
    (pa : c*x = 1-a) (qa : c*y = a) (pb : d*u = 1-b) (qb : d*v = b)
    (unit1 : x^2+y^2=1) :
    (a-b)^2 ≤ (x-u)^2+(y-v)^2 := by
  have det : a-b = c*d*(y*u-x*v) := by
    calc
      a-b = a*(1-b)-(1-a)*b := by ring
      _ = (c*y)*(d*u)-(c*x)*(d*v) := by rw [qa,pb,pa,qb]
      _ = _ := by ring
  have t : (c*d)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right C (sq_nonneg _)).trans (by simpa using D)
  rw [det, mul_pow]
  refine (mul_le_mul_of_nonneg_right t (sq_nonneg _)).trans ?_
  have h : (x-u)^2+(y-v)^2 =
      (y*u-x*v)^2 + (1-x*u-y*v)^2 := by
    have h1 := congrArg (fun z : ℝ => z*(u^2+v^2)) unit1
    dsimp at h1
    nlinarith only [h1,unit1]
  rw [h,one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {K E : Type} [Fintype K] [Fintype E]

def avg (w f : K → ℝ) := ∑ k, w k * f k

theorem scatter (w f : K → ℝ) (h : ∑ k, w k = 1) :
    (∑ k, ∑ j, w k * w j * (f k - f j)^2) =
    2*(avg w (fun k => (f k)^2)-(avg w f)^2) := by
  have inner (k : K) :
      (∑ j, w k * w j * (f k - f j)^2) =
        w k * (f k)^2 - 2 * avg w f * (w k * f k) +
        avg w (fun j => (f j)^2) * w k := by
    calc
      _ = ∑ j, ((w k * (f k)^2) * w j - 2 * (w k * f k) * (w j * f j)
                     + w k * (w j * (f j)^2)) := by
              exact sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        unfold avg
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h]
        ring
  simp_rw [inner]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h]
  unfold avg
  ring

theorem leak (w a x y : K → ℝ) (nn : ∀ k, 0 ≤ w k)
    (hw : ∑ k, w k = 1) (unit : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (bound : ∀ k j, (a k - a j)^2 ≤ (x k - x j)^2 + (y k - y j)^2) :
    avg w (fun k => a k ^ 2) - (avg w a)^2 ≤ 1 - (avg w x)^2 - (avg w y)^2 := by
  have m : (∑ k, ∑ j, w k * w j * (a k - a j)^2) ≤
           (∑ k, ∑ j, w k * w j * (x k - x j)^2) +
           (∑ k, ∑ j, w k * w j * (y k - y j)^2) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (bound k j) (mul_nonneg (nn k) (nn j))
  rw [scatter w a hw, scatter w x hw, scatter w y hw] at m
  have q : avg w (fun k => x k ^ 2) + avg w (fun k => y k ^ 2) = 1 := by
    unfold avg
    rw [← sum_add_distrib]
    simp_rw [← mul_add, unit, mul_one]
    exact hw
  linarith

theorem total (w : K → ℝ) (a : E → K → ℝ) (loss : E → ℝ)
    (nn : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (cap : ∀ k, (∑ e, a e k * (1-a e k)) ≤ 1/4)
    (each : ∀ e, avg w (fun k => a e k ^ 2) - (avg w (a e))^2 ≤ loss e) :
    (∑ e, avg w (a e) * (1-avg w (a e))) - 1/4 ≤ ∑ e, loss e := by
  have p : ∑ e, avg w (fun k => a e k * (1-a e k)) ≤ 1/4 := by
    unfold avg
    rw [sum_comm]
    calc
      _ ≤ ∑ k, w k * (1/4) := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cap k) (nn k)
      _ = 1/4 := by rw [← sum_mul, hw, one_mul]
  have h : ∀ e, avg w (a e) * (1-avg w (a e)) ≤
      loss e + avg w (fun k => a e k * (1-a e k)) := by
    intro e
    have m : avg w (fun k => a e k * (1-a e k)) =
        avg w (a e) - avg w (fun k => (a e k)^2) := by
      unfold avg
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    rw [m]
    nlinarith only [each e]
  have z := sum_le_sum (s := univ) (fun e _ => h e)
  rw [sum_add_distrib] at z
  linarith

/-- A support meeting at most one cut on both sides has conditional
    spread at most a quarter, even with an asymmetric outcome. -/
theorem cap (a : E → ℝ) (one : ∀ i j, a i * (1-a i) ≠ 0 →
      a j * (1-a j) ≠ 0 → i = j) :
    (∑ i, a i * (1-a i)) ≤ 1/4 := by
  classical
  by_cases h : ∃ i, a i * (1-a i) ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · nlinarith [sq_nonneg (a i - 1/2)]
    · intro j _ hj
      by_contra hh
      exact hj (one j i hh hi)
    · simp
  · push_neg at h
    simp [h]

#print axioms chord
#print axioms scatter
#print axioms leak
#print axioms total
#print axioms cap
end ClockLeak
