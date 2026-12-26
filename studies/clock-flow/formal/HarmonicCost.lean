import ClockFlow.SineDrift
import Mathlib.Analysis.Real.Pi.Bounds

/-! Only three energy comparisons on the finite trigonometric
approximation are needed. No infinite Fourier series convergence
is assumed in the algebraic estimate. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

open Real

def power (x : ℝ) (f : ℝ → ℝ) := ∫ t in x..x+2*π, (f t)^2

theorem power_pos (x : ℝ) (f : ℝ → ℝ) : 0 ≤ power x f :=
  intervalIntegral.integral_nonneg (by linarith [pi_pos]) (fun _ _ => sq_nonneg _)

theorem power_sum {I H : ℝ → ℝ} (p : Continuous I) (q : Continuous H) (x : ℝ) :
    power x I ≤ 2*(power x (I-H)+power x H) := by
  have w := (p.sub q).pow 2
  have c := q.pow 2
  let y := x+2*π
  have t := intervalIntegral.integral_mono_on (μ := volume) (by unfold y; linarith [pi_pos] : x ≤ y)
    ((p.pow 2).intervalIntegrable _ _) ((continuous_const.mul (w.add c)).intervalIntegrable _ _)
    (show ∀ z ∈ Set.Icc x y, (I z)^2 ≤ 2*((I z-H z)^2+(H z)^2) from
      fun z _ => by nlinarith [sq_nonneg (I z-2*H z)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (w.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at t
  exact t

theorem power_cap {I : ℝ → ℝ} (p : Continuous I) (k : ∀ t, |I t| ≤ D^2/2) (x : ℝ) :
    power x I ≤ 2*π*(D^4/4) := by
  have t := intervalIntegral.integral_mono_on (μ := volume) (by linarith [pi_pos] : x ≤ x+2*π)
    ((p.pow 2).intervalIntegrable _ _) (intervalIntegrable_const (c := D^4/4))
    (fun z _ => by linarith [pow_le_pow_left₀ (abs_nonneg _) (k z) 2,sq_abs (I z)])
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at t
  exact t

/-- p and q are the low parts of the real and imaginary trial functions.
U and V are the two parts above the first harmonic. R is the residual
from fitting the true imaginary part. -/
structure Trial (X Y R : ℝ → ℝ) (D ε : ℝ) where
  p : ℝ → ℝ
  q : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  cx : Continuous X
  cy : Continuous Y
  cr : Continuous R
  cp : Continuous p
  cq : Continuous q
  cu : Continuous U
  cv : Continuous V
  chord : ∀ t, |X t| ≤ D^2/2
  accuracy : ∀ x, power x (p+U-X)+power x (Y-q-V) ≤ 2*π*(25*ε^2)
  equal : ∀ x, power x V = power x U
  lower : ∀ x, power x U ≤ power x (p+U)
  fit : ∀ x, power x R ≤ power x (Y-q)

namespace Trial
variable {X Y R : ℝ → ℝ} (h : Trial X Y R D ε)
include h

theorem full (k : 0 ≤ ε) (x : ℝ) :
    power x R ≤ 2*π*(10*ε+D^2)^2 := by
  have d := power_sum (I := h.p+h.U) (h.cp.add h.cu) h.cx x
  have g := power_sum (I := Y-h.q) (h.cy.sub h.cq) h.cv x
  linarith only [h.accuracy x,power_cap h.cx h.chord x,h.equal x,h.lower x,h.fit x,d,g,
    power_pos x (Y-h.q-h.V),mul_nonneg (mul_nonneg pi_pos.le k) (sq_nonneg D)]

theorem unit (k : 0 ≤ ε) (x : ℝ) :
    (∫ z in x..x+1, (R z)^2) ≤ 8*(10*ε+D^2)^2 := by
  have d := intervalIntegral.integral_mono_interval (μ := volume) (f := fun y => (R y)^2)
    le_rfl (by linarith : x ≤ x+1) (show x+1 ≤ x+2*π by linarith [pi_gt_three])
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((h.cr.pow 2).intervalIntegrable _ _)
  apply d.trans
  apply (h.full k x).trans
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (sq_nonneg _)

end Trial
end ClockFlow.Calibration
