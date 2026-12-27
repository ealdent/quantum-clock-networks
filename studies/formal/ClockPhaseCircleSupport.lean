import Formal.ClockPhaseCircleContact

/-!
Equality forces every positive-weight chord to belong to the regular m-gon. The test includes horizontal coincidences modulo π.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def OnGrid (m : ℕ) (w a : I → ℝ) :=
  ∀ i, w i ≠ 0 → sin ((m:ℝ)*a i) = 0

theorem product (x : ℝ) (m : ℕ) :
    sin x ^ 2 * kernel (cos (2*x)) m = sin ((m:ℝ)*x)^2 := by
  have h := congrArg (fun y => (1-y)*kernel (cos (2*x)) m) (double x)
  dsimp only at h
  have c := identity (2*x) m
  rw [show (m:ℝ)*(2*x) = 2*((m:ℝ)*x) by ring,double ((m:ℝ)*x)] at c
  linarith only [h,c]

theorem support (q : ∀ i, 0 ≤ w i)
    (h : residual w a 3 m = atom w a * ((m:ℝ)^2 / (3-1))) :
    OnGrid m w a := by
  unfold atom residual at h
  rw [sum_mul] at h
  have d (i : I) (_ : i ∈ (univ : Finset I)) :
      (if sin (a i) = 0 then w i else 0)*((m:ℝ)^2 / (3-1)) ≤
        w i * (kernel (cos (2*a i)) m / (3 - cos (2*a i))) := by
    split
    · next e => rw [double,e];norm_num [peak]
    next =>
      rw [zero_mul]
      exact mul_nonneg (q i) (div_nonneg (nonnegative _ _)
        (by linarith only [cos_le_one (2*a i)]))
  intro i hi
  have y := (sum_eq_sum_iff_of_le d).mp h.symm i (mem_univ _)
  apply sq_eq_zero_iff.mp
  rw [← product]
  by_cases z : sin (a i) = 0
  · rw [z];ring
  rw [if_neg z,zero_mul] at y
  have v := (mul_eq_zero.mp y.symm).resolve_left hi
  have f := (div_eq_zero_iff.mp v).resolve_right (by linarith only [cos_le_one (2*a i)])
  rw [f,mul_zero]

end ClockNetwork.PhaseCircle
