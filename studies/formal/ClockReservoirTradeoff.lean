import Formal.ClockReservoirOrigin

/-!
At fixed outcome count, the mixing probability falls
as the inverse square of the ladder length, while the
energy variance grows at most quadratically.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

variable (m : ℕ) [NeZero m]
def scale (n : ℕ) := step n ^ 2 + 1
def error (n m : ℕ) := 1 - signal (quality n) m
omit [NeZero n] in
theorem step_positive : 0 < scale n := by unfold scale; positivity

theorem error_nn : 0 ≤ error n m :=
  sub_nonneg.mpr (signal_iv _ (quality_iv n).1 (quality_iv n).2).2

theorem square_error : error n m * scale n ≤ 10 * m := by
  have h := lost (m:=m) _ (quality_iv n).2
  have a := step_positive n
  have g : (1-quality n) * scale n ≤ 10 := by
    rw [quality,show matchRate n = 1-5/scale n from rfl]
    field_simp
    linarith
  exact (mul_le_mul_of_nonneg_right h a.le).trans (by
    rw [mul_assoc,mul_comm (10:ℝ)]
    exact mul_le_mul_of_nonneg_left g (by positivity))

omit [NeZero n] in
theorem variance_bound : spread n * 28 ≤ scale n := by
  have a := step_positive n
  rw [spread,show matchRate n = 1-5/scale n from rfl,
    show step n ^ 2 + 5 = scale n + 4 by rw [scale];ring]
  field_simp
  linarith

theorem product_bound : error n m * spread n ≤ 5 * m / 14 := by
  have p := mul_le_mul_of_nonneg_left (variance_bound n) (error_nn n m)
  linarith only [p,square_error n m]

end ClockNetwork.Reservoir
