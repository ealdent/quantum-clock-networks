import Formal.ClockLampReturnPeriod

/-!
The probability lost at a phasor peak is exactly a mean
square deviation. Positive weight at each coordinate makes
a peak rigid, including phases of very small weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
variable {I : Type} [Fintype I]

def center (w : I → ℝ) (z : I → ℂ) := ∑ i, (w i:ℂ) * z i

theorem variance {w : I → ℝ} {z : I → ℂ} (u : ∑ i, w i = 1)
    (m : ∀ i, Complex.normSq (z i) = 1) :
    ∑ i, w i * Complex.normSq (z i - center w z) = 1 - Complex.normSq (center w z) := by
  let c := center w z
  have j : ∑ i, w i * (z i * conj c).re = Complex.normSq c := by
    have e : ∑ i, w i * (z i * conj c).re = (center w z * conj c).re := by
      simp [center,sum_mul,Complex.re_sum,mul_assoc,Complex.mul_re]
    rw [e]
    change (c * conj c).re = _
    rw [Complex.mul_conj,Complex.ofReal_re]
  simp only [Complex.normSq_sub,m,mul_sub,mul_add,mul_one,
    mul_left_comm (w _) (2:ℝ),sum_sub_distrib,sum_add_distrib,u,← sum_mul,← mul_sum]
  rw [j]
  ring

theorem aligned {w : I → ℝ} {z : I → ℂ} (u : ∑ i, w i = 1)
    (p : ∀ i, 0 < w i) (m : ∀ i, Complex.normSq (z i) = 1)
    (e : Complex.normSq (center w z) = 1) (i : I) : z i = center w z := by
  have h := variance u m
  rw [e,sub_self] at h
  have d := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (p i).le
    (Complex.normSq_nonneg _))).mp h i (mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (p i).ne'))

end ClockNetwork.LampReturn
