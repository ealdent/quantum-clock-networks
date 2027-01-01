import ClockFlow.Rigidity
import Mathlib.Algebra.Module.End

/-! Real spectral coordinates, with the whole ground code retained.
No simplicity, graph, commutation, or ranks of the two readings are used. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def act (T : End ℝ E) : ℕ → E → E
  | 0, y => y
  | 1, y => T y
  | m+2, y => (2:ℝ) • T (act T (m+1) y) - act T m y

theorem vanish_act (T B : End ℝ E) (a : E) (m : ℕ)
    (h : ∀ k ≤ m, B ((T^k) a) = 0) : B (act T m a) = 0 := by
  suffices ∀ k n : ℕ, n+k ≤ m → B ((T^n) (act T k a)) = 0 by
    simpa using this m 0 (by simp)
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact fun n p => h n p
  | one =>
    intro n p
    simpa only [act,pow_succ,End.mul_apply] using h (n+1) p
  | more k v w =>
    intro n p
    have e := w (n+1) (by omega)
    rw [pow_succ,End.mul_apply] at e
    rw [act,map_sub,map_smul,map_sub,map_smul,e,v n (by omega),smul_zero,sub_zero]

theorem act_coordinate (T R : End ℝ E) (z : ℝ) (h : ∀ y, R (T y) = z • R y)
    (m : ℕ) (y : E) : R (act T m y) = wave m z • R y := by
  induction m using Nat.twoStepInduction with
  | zero => rw [act,wave,one_smul]
  | one => rw [act,wave,h]
  | more m p q =>
    rw [act,map_sub,map_smul,h,q,p,wave]
    module

variable [Fintype J] {t : ℝ}

structure Spectrum (J E : Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) where
  T : End ℝ E
  P : End ℝ E
  Q : J → End ℝ E
  x : J → ℝ
  band : ∀ j, |x j| ≤ 1
  ground : ∀ y, P (T y) = t • P y
  excited : ∀ j y, Q j (T y) = x j • Q j y
  proj : ∀ y, P (P y) = P y
  away : ∀ j y, Q j (P y) = 0
  parseval : ∀ y, ‖y‖^2 = ‖P y‖^2 + ∑ j, ‖Q j y‖^2

namespace Spectrum
variable (S : Spectrum J E t)

theorem product (u v : E) : inner ℝ u v =
    inner ℝ (S.P u) (S.P v) + ∑ j, inner ℝ (S.Q j u) (S.Q j v) := by
  have a := S.parseval (u+v)
  simp only [map_add,norm_add_sq_real,sum_add_distrib,← mul_sum] at a
  linarith [S.parseval u,S.parseval v]

theorem project {v : E} (h : S.P v = v) (u : E) : inner ℝ v (S.P u) = inner ℝ v u := by
  have e (j : J) : S.Q j v = 0 := by rw [← h,S.away]
  conv_rhs => rw [S.product,h]
  simp [e]

theorem ground_act (m : ℕ) (y : E) :
    S.P (act S.T m y) = wave m t • S.P y :=
  act_coordinate _ _ _ S.ground _ _

theorem excited_act (j : J) (m : ℕ) (y : E) :
    S.Q j (act S.T m y) = wave m (S.x j) • S.Q j y :=
  act_coordinate _ _ _ (S.excited j) _ _

theorem contract (y : E) : ‖S.P y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  conv_rhs => rw [S.parseval]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Spectrum
end ClockFlow.Distance
