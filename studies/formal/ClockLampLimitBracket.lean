import Formal.ClockLampLimitInterval

/-!
Certified probability ceiling to nine decimal places. Its
distance from the total weight is strictly positive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate

theorem square_bounds : (400222613/10^9)^2 < square x₀ y₀ z₀ tailSq ∧
    square x₀ y₀ z₀ tailSq < (400222614/10^9)^2 := by
  have l : 11183078703/10^11 ≤ z₀ := by unfold z₀; linarith [r2_bound,r8_bound]
  have m : z₀ ≤ 11183078705/10^11 := by unfold z₀; linarith [r2_bound,r8_bound]
  have h : 9973426450/10^11 ≤ x₀+y₀-4*x₀*y₀ := by linarith [joint_bounds,r2_bound,r8_bound]
  have j : x₀+y₀-4*x₀*y₀ ≤ 9973426461/10^11 := by linarith [joint_bounds,r2_bound,r8_bound]
  have n : 0 < z₀ := short.2.2.2.2.1
  have a : 0 < 1-2*z₀ := by linarith
  have b : 0 < x₀*y₀ := by linarith [joint_bounds.1]
  have c : 0 < x₀+y₀-4*x₀*y₀ := by linarith
  have k := tail_pos_sq
  have d := mul_le_mul joint_bounds.1 (show 1-2*(11183078705/10^11) ≤ 1-2*z₀ by linarith)
    (by norm_num) b.le
  have e := mul_le_mul joint_bounds.2 (show 1-2*z₀ ≤ 1-2*(11183078703/10^11) by linarith)
    a.le (by norm_num)
  have f := div_le_div₀ (mul_nonneg k.le c.le)
    (mul_le_mul tail_bounds.1 h (by norm_num) k.le) n m
  have g := div_le_div₀ (by norm_num : (0:ℝ) ≤ (802287216/10^11)*(9973426461/10^11))
    (mul_le_mul tail_bounds.2 j c.le (by norm_num))
    (by norm_num) l
  unfold square
  exact ⟨lt_of_lt_of_le (by norm_num) (add_le_add d f),lt_of_le_of_lt (add_le_add e g) (by norm_num)⟩

theorem bracket : 900222613/10^9 < 1/2+ceiling ∧ 1/2+ceiling < 900222614/10^9 := by
  have d : 0 < square x₀ y₀ z₀ tailSq := lt_trans (by norm_num) square_bounds.1
  have h : ceiling^2 = square x₀ y₀ z₀ tailSq := Real.sq_sqrt d.le
  have n : 0 ≤ ceiling := Real.sqrt_nonneg _
  constructor <;> nlinarith [square_bounds]

theorem strict : 0 < ceiling ∧ ceiling < weight (amplitudes 1 1) := by
  constructor <;> linarith [bracket,weight_bounds]

end ClockNetwork.LampLimit
