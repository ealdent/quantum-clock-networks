import Formal.ClockRegisterEvolution

/-!
Uniqueness for the physical Schrödinger equation. The
initial amplitudes determine the whole trajectory in the ambient
space. There is no assumption about later support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
open Complex (I)

variable {G : Operator X} (s : SymmetricOp G)
variable {u v : ℝ → X → ℂ} (h : Schrodinger G u) (p : Schrodinger G v)

include s h

theorem norm_fixed (τ : ℝ) : weight (u τ) = weight (u 0) := by
  have a (t : ℝ) : HasDerivAt (fun w => dot (u w) (u w)) 0 t := by
    have r := HasDerivAt.fun_sum (u:=univ) fun x _ => (derivative_conj (h t x)).mul (h t x)
    have k : (0:ℂ) = I * dot (G (u t)) (u t) - I * dot (u t) (G (u t)) := by
      rw [s (u t) (u t),sub_self]
    rw [k]
    convert r using 1
    simp only [dot,mul_sum,← sum_sub_distrib,map_mul,map_neg,Complex.conj_I]
    exact sum_congr rfl fun _ _ => by ring
  have b := is_const_of_deriv_eq_zero (f:=fun t => dot (u t) (u t))
    (fun t => (a t).differentiableAt) (fun t => (a t).deriv) τ 0
  rwa [dot_self,dot_self,Complex.ofReal_inj] at b

include p
theorem unique_run (a : u 0 = v 0) : u = v := by
  let w := fun t => u t - v t
  have k : Schrodinger G w := by
    intro t x
    convert (h t x).sub (p t x) using 1
    simp only [w,map_sub,Pi.sub_apply,mul_sub]
  funext t x
  have z := norm_fixed s k t
  rw [show w 0 = 0 from by simp [w,a],show weight (0 : X → ℂ) = 0 from by simp [weight]] at z
  have d := (sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (w t i))).mp z x
    (mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp d)

end ClockNetwork.Register
