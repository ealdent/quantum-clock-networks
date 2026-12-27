import Formal.ClockLampDeficitSpeed

/-!
Control the complex pulse on a fixed interval of scaled time
using the linear term of the exponential and a quadratic
remainder.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {a t : ℝ} (j : |a*t| ≤ 1/100)
include j

theorem angle (i : Fin 5) :
    ‖LampLimit.dial five a t i - LampLimit.dial five a 0 i‖ ≤ five i * (11/1000) := by
  let x : ℂ := ((-(a*five i)*t:ℝ):ℂ)*Complex.I
  have e : ‖x‖ = five i * |a*t| := by
    rw [show x = ((-(a*five i)*t:ℝ):ℂ)*Complex.I from rfl,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_nonneg (range i).1,
      abs_mul]
    ring
  have b : ‖x‖ ≤ five i / 100 := by
    rw [e]
    linarith [mul_le_mul_of_nonneg_left j (range i).1]
  have c : ‖x‖ ≤ 6/100 := by linarith [(range i).2]
  have k := Complex.norm_exp_sub_one_sub_id_le (x:=x) (by linarith)
  have w := (norm_sub_norm_le (Complex.exp x-1) x).trans k
  have s : ‖Complex.exp x-1‖ ≤ five i * (11/1000) := by
    nlinarith only [c,w,b,norm_nonneg x]
  simpa only [LampLimit.dial,rotation,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero] using s

theorem window {α β : ℂ} (h : Complex.normSq α = 1) (k : Complex.normSq β = 1) :
    ‖pulse (amplitudes α β) (LampLimit.dial five a t) -
      pulse (amplitudes α β) (LampLimit.dial five a 0)‖ ≤ 12/1000 := by
  rw [pulse,pulse,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, LampLimit.mass i * five i * (11/1000) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,norm_mul,size h k,mul_assoc]
      exact mul_le_mul_of_nonneg_left (angle j i) (mass_pos i).le
    _ ≤ _ := by rw [← sum_mul]; linarith [speed]

end ClockNetwork.LampDeficit
