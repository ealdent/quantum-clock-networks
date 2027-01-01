import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import ModularTime.AreaFreeWeights

/-! Transfer a first spectral weight through a measurement, without
diagonalizing its effects. Work with real coefficients on a finite
sum of arbitrary vectors (for example projections onto eigenspaces).
Output vectors can belong to any real normed space. -/
noncomputable section
namespace ModularTime.Gowdy.Transfer
open Real Set MeasureTheory Finset
set_option maxHeartbeats 1050000

variable {I J H : Type*} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H]

def ratio (t x : ℝ) := x / (t+x)

omit [NormedSpace ℝ H] in
theorem split {x y : H} {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) :
    t * (ratio t l * ‖x+y‖^2) ≤ l*‖x‖^2 + t*‖y‖^2 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2)
      (show 0 ≤ ratio t l by unfold ratio; positivity)) ht.le).trans ?_
  unfold ratio
  have h : 0 < t+l := by positivity
  field_simp
  nlinarith only [sq_nonneg (l*‖x‖-t*‖y‖)]

theorem exact_split {l t m : ℝ} (ht : 0 < t) (hl : 0 ≤ l) :
    l*(1 - ratio t l)^2*m + t*(ratio t l ^ 2*m) = t*(ratio t l*m) := by
  unfold ratio
  have h : 0 < t+l := by positivity
  field_simp
  ring

variable {s : Finset I} {m l : I → ℝ} {w : J → ℝ}
    {T : (I → ℝ) →ₗ[ℝ] (J → H)}

theorem resolvent (hl : ∀ i, 0 ≤ l i) (hw : ∀ j, 0 ≤ w j)
    (hu : ∀ f, ∑ j, ‖T f j‖^2 ≤ ∑ i ∈ s, f i^2*m i)
    (hq : ∀ f, ∑ j, w j * ‖T f j‖^2 ≤ ∑ i ∈ s, l i*f i^2*m i)
    {t : ℝ} (ht : 0 < t) :
    ∑ j, ratio t (w j) * ‖T 1 j‖^2 ≤ ∑ i ∈ s, ratio t (l i)*m i := by
  let v := fun i => ratio t (l i)
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ ∑ j, (w j * ‖T (1-v) j‖^2 + t*‖T v j‖^2) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have he : T 1 j = T (1-v) j + T v j := by
        simp only [map_sub,Pi.sub_apply,sub_add_cancel]
      rw [he]
      exact split ht (hw j)
    _ ≤ (∑ i ∈ s, l i*(1-v) i^2*m i) + t*(∑ i ∈ s, v i^2*m i) := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (hq _) (mul_le_mul_of_nonneg_left (hu _) ht.le)
    _ = _ := by
      rw [mul_sum,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun i _ => exact_split ht (hl i)

end ModularTime.Gowdy.Transfer
