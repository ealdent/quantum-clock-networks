import Formal.ClockCircleStabilityIntegral

/-!
The same kernel is the squared length of a geometric sum. This identity converts the numerical deficit into a statement about the density matrices at calibrated dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate


theorem distance (x : ℝ) : ‖spin x - 1‖^2 = 2*(1-cos x) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,(ToneRead.components _).1,(ToneRead.components _).2]
  linarith only [sin_sq_add_cos_sq x]

theorem sum (x : ℝ) (m : ℕ) :
    ‖∑ k : Fin m, spin x ^ k.val‖^2 = kernel (cos x) m := by
  by_cases h : spin x = 1
  · have t := congrArg Complex.re h
    rw [(ToneRead.components x).1,Complex.one_re] at t
    simp [h,t,peak]
  rw [Fin.sum_univ_eq_sum_range (fun k => spin x ^ k)]
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  rw [← mul_pow,← norm_mul,mul_geom_sum,ToneRead.power,distance,distance,mul_assoc,identity]

end ClockNetwork.CircleStability
