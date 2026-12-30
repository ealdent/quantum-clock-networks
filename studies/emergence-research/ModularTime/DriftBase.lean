import ModularTime.DelayUniform
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace ModularTime.Drift
variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]

/-- Quantitative stability of squaring near the identity. No commutativity
hypothesis or spectral decomposition. -/
theorem near_square {x y : A} (h : ‖x-1‖ + ‖y-1‖ ≤ 1/2) :
    3/2 * ‖x-y‖ ≤ ‖x*x-y*y‖ := by
  have e : (x-y)+(x-y) =
      (x*x-y*y) - ((x-1)*(x-y)+(x-y)*(y-1)) := by noncomm_ring
  have q : ‖(x-y)+(x-y)‖ = 2*‖x-y‖ := by
    rw [← two_smul ℝ, norm_smul,Real.norm_ofNat]
  have r := norm_sub_le (x*x-y*y) ((x-1)*(x-y)+(x-y)*(y-1))
  rw [← e,q] at r
  have v := norm_add_le_of_le (norm_mul_le (x-1) (x-y)) (norm_mul_le (x-y) (y-1))
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))]

omit [NormedSpace ℝ A] in
theorem mul_error {x y a b : A} (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖x*y-a*b‖ ≤ ‖x-a‖ + ‖y-b‖ := by
  rw [show x*y-a*b=(x-a)*b+x*(y-b) by noncomm_ring]
  apply norm_add_le_of_le
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

/-- Measured angle, multiplication defect and a single high-precision step.
The defect is scaled by the first argument relative to the step size. -/
structure Step (C T : ℝ → A) (h q e : ℝ) : Prop where
  time : 0 < h
  defect : 0 ≤ q
  precision : 0 ≤ e
  group : ∀ s t, T (s+t) = T s * T t
  bounded : ∀ t, ‖T t‖ ≤ 1
  contract : ∀ t, ‖C t‖ ≤ 1
  measured : ‖C h-T h‖ ≤ e
  small : ∀ t, 0 ≤ t → t ≤ h → ‖C t - 1‖ + ‖T t - 1‖ ≤ 1/2
  product : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → t ≤ h →
    ‖C (s+t)-C s*C t‖ ≤ (1+s/h)*q

end ModularTime.Drift
