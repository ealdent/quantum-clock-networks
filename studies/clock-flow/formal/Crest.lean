import ClockFlow.GoldenSpikes

/-! A periodic error controlled on unit windows. Only the bound
on how fast the residual can decrease is needed for the estimate. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

structure Crest (R : ℝ → ℝ) (W : ℝ) : Prop where
  continuous : Continuous R
  slow : ∀ x y, x ≤ y → R x - R y ≤ 2*(y-x)
  bounded : ∀ x, |R x| ≤ 4
  energy : ∀ x, (∫ z in x..x+1, (R z)^2) ≤ 8*W^2

namespace Crest
variable {R : ℝ → ℝ} (c : Crest R W)
include c

theorem interval {l : ℝ} (p : 0 ≤ l) (k : l ≤ 4)
    (d : ∀ z, x ≤ z → z ≤ x+l/4 → (l/2)^2 ≤ (R z)^2) :
    l^3 ≤ 128*W^2 := by
  have i : x ≤ x+l/4 := by linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (l/2)^2)
    i intervalIntegrable_const ((c.continuous.pow 2).intervalIntegrable _ _) (fun z w => d z w.1 w.2)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at h
  have b := intervalIntegral.integral_mono_interval (μ := volume) (f := fun y => (R y)^2)
    le_rfl i (show x+l/4 ≤ x+1 by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((c.continuous.pow 2).intervalIntegrable _ _)
  linarith only [h,b,c.energy x]

theorem height (x : ℝ) : |R x|^3 ≤ 128*W^2 := by
  have p := abs_nonneg (R x)
  rcases le_total 0 (R x) with k|k
  · apply c.interval (x := x) p (c.bounded x)
    intro z d w
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_of_nonneg k] at w ⊢
    linarith [c.slow x z d]
  · apply c.interval (x := x-|R x|/4) p (c.bounded x)
    intro z d w
    rw [← neg_sq (R z)]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_of_nonpos k] at d w ⊢
    linarith [c.slow z x (by linarith)]

end Crest
end ClockFlow.Calibration
