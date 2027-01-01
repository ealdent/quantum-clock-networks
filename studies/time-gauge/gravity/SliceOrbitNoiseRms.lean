import SliceKick
import Mathlib.Algebra.QuadraticDiscriminant

/-! # A quadratic bound on a uniformly chosen pulse -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open MeasureTheory

def rms (X : ℝ → ℝ) : ℝ := Real.sqrt (∫ r in (0:ℝ)..1, (X r)^2)

theorem rms_nonneg (X : ℝ → ℝ) : 0 ≤ rms X := Real.sqrt_nonneg _

theorem rms_sq (X : ℝ → ℝ) : rms X ^ 2 = ∫ r in (0:ℝ)..1, (X r)^2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

theorem rms_cap {X : ℝ → ℝ} (hX : Continuous X) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ r, |X r| ≤ b) : rms X ≤ b := by
  apply (sq_le_sq₀ (rms_nonneg _) hb).mp
  rw [rms_sq]
  simpa using intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((hX.pow 2).intervalIntegrable _ _) (intervalIntegrable_const (c:=b^2))
    (fun x _ => (sq_le_sq.mpr ((hx x).trans (le_abs_self b))))

theorem rms_pair {X Y D : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hD : Continuous D) (hle : ∀ r, |D r| ≤ 2 * X r * Y r) :
    |∫ r in (0:ℝ)..1, D r| ≤ 2 * rms X * rms Y := by
  have h : ∀ x, 0 ≤ (rms X)^2 * (x*x) + (∫ r in (0:ℝ)..1, D r)*x + (rms Y)^2 := by
    intro x
    rw [rms_sq,rms_sq,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (((hX.pow 2).mul continuous_const).intervalIntegrable _ _)
        ((hD.mul continuous_const).intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((((hX.pow 2).mul continuous_const).add
        (hD.mul continuous_const)).intervalIntegrable _ _) ((hY.pow 2).intervalIntegrable _ _)]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro r _
    rcases le_total 0 x with h|h
    · nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hle r)).1 h,
        sq_nonneg (X r*x - Y r)]
    · nlinarith only [mul_le_mul_of_nonpos_right (abs_le.mp (hle r)).2 h,
        sq_nonneg (X r*x + Y r)]
  apply (sq_le_sq₀ (abs_nonneg _) (by have := rms_nonneg X; have := rms_nonneg Y; positivity)).mp
  rw [sq_abs]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]
#print axioms rms_nonneg
#print axioms rms_sq
#print axioms rms_cap
#print axioms rms_pair

end Kick

end ADM.Slice
