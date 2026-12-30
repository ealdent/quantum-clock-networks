import ModularTime.FifthCubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace ModularTime.Fifth
open Finset
open scoped ComplexConjugate

variable {n : ℕ} {J : Type*} [Fintype J]

def ph (t : ℝ) (x : ℝ) := Complex.exp (-(↑(t*x))*Complex.I)

def orbit (D : Mat n) (t : ℝ) : Mat n :=
  Matrix.of fun u j => D u j * ph t ((u.val:ℝ)-j.val)

def mix (D : Mat n) (t b : J → ℝ) : Mat n := ∑ i, (b i:ℂ) • orbit D (t i)

def fourier (t b : J → ℝ) (m : ℕ) := ∑ i, (b i:ℂ) * ph (t i) m

theorem ph_flip (s x y : ℝ) : ph s (y-x) = conj (ph s (x-y)) := by
  rw [ph,ph,← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem mixed {D : Mat n} (h : ∀ u j, D j u = conj (D u j)) (d : ∀ u, D u u = 0)
    (t b : J → ℝ) : Batch D (fourier t b) (mix D t b) := by
  constructor
  · intro u j q
    rw [mix,Matrix.sum_apply,fourier,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have k : j.val ≤ u.val := q.le
    rw [Matrix.smul_apply,smul_eq_mul,orbit,Matrix.of_apply,Nat.cast_sub k]
    ring
  · intro u
    rw [mix,Matrix.sum_apply]
    exact sum_eq_zero fun i _ => by rw [Matrix.smul_apply,orbit,Matrix.of_apply,d,zero_mul,smul_zero]
  intro u j
  rw [mix,Matrix.sum_apply,Matrix.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    orbit,Matrix.of_apply,Matrix.of_apply,map_mul,map_mul,
    Complex.conj_ofReal,h u j,ph_flip (t i) (u.val:ℝ) (j.val:ℝ)]

theorem hidden {D : Mat n} (h : ∀ u j, D j u = conj (D u j)) (d : ∀ u, D u u = 0)
    (c : Paired D) (t b : J → ℝ) (k : ℕ) (bound : k ≤ 4) :
    ((mix D t b)^k) 0 0 = ((mix (-D) t b)^k) 0 0 := by
  have e : mix (-D) t b = - mix D t b := by
    have a (s : ℝ) : orbit (-D) s = -orbit D s := by
      ext i j
      rw [Matrix.neg_apply,orbit,orbit,Matrix.of_apply,Matrix.of_apply,Matrix.neg_apply,neg_mul]
    simp only [mix,a,smul_neg,sum_neg_distrib]
  rw [e]
  have m := mixed h d t b
  interval_cases k
  · rw [pow_zero,pow_zero]
  · rw [pow_one,pow_one,Matrix.neg_apply,m.diagonal,neg_zero]
  · rw [sq,sq,neg_mul_neg]
  · rw [show (-mix D t b)^3 = -(mix D t b)^3 by simp [pow_succ],
      Matrix.neg_apply,m.cubic c,neg_zero]
  rw [show (-mix D t b)^4 = (mix D t b)^4 by simp [pow_succ]]

end ModularTime.Fifth

