import Formal.ClockLampLimitModulus

/-!
Weighted Cauchy–Schwarz for the absolute lamp differences,
using the norm of the sum and the norm of the difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]

def energy (q : A → ℝ) (u : A → ℂ) := ∑ i, q i * Complex.normSq (u i)

def variation (q : A → ℝ) (u v : A → ℂ) :=
  ∑ i, q i * |Complex.normSq (u i) - Complex.normSq (v i)|

def inner (q : A → ℝ) (u v : A → ℂ) := ∑ i, (q i:ℂ) * (u i * conj (v i))

variable (q : A → ℝ) (u v : A → ℂ)
theorem weighted (b : ∀ i, 0 ≤ q i) :
    variation q u v ^ 2 ≤ energy q (u+v) * energy q (u-v) := by
  let f (x : A → ℂ) (i : A) := Real.sqrt (q i) * ‖x i‖
  have e (x : A → ℂ) : (∑ i, f x i ^ 2) = energy q x := by
    exact sum_congr rfl fun i _ => by
      unfold f
      rw [mul_pow,Real.sq_sqrt (b i),Complex.normSq_eq_norm_sq]
  have m := sum_mul_sq_le_sq_mul_sq univ (f (u+v)) (f (u-v))
  rw [e,e] at m
  apply le_trans _ m
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (b i) (abs_nonneg _))
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (intensity (u i) (v i)) (b i)).trans_eq
  unfold f
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← pow_two,Real.sq_sqrt (b i)]

theorem correlation : (inner q u v).re = ∑ i, q i * (u i * conj (v i)).re := by
  simp [inner,Complex.re_sum,Complex.mul_re]

theorem product :
    energy q (u+v) * energy q (u-v) =
      (energy q u + energy q v)^2 - 4*(inner q u v).re^2 := by
  simp only [correlation,energy,Pi.add_apply,Pi.sub_apply,Complex.normSq_add,
    Complex.normSq_sub,mul_add,mul_sub,mul_left_comm (q _) (2:ℝ),sum_add_distrib,
    sum_sub_distrib,← mul_sum]
  ring

end ClockNetwork.LampLimit
