import Formal.ClockWitnessCoupling

/-!
A slow clock can make the necessary strength small in absolute
units. The strength times the interval between ticks depends
only on the number of distinguishable readings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Real Filter Topology

def strength (δ : ℝ) (d : ℕ) := δ * √(spread d)
def productTarget (d : ℕ) := 2*π * √((1-(1/(d:ℝ))^2)/6)

theorem spread_nn : 0 ≤ spread d := by
  have k : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  unfold spread
  nlinarith

theorem strength_sq (δ : ℝ) : strength δ d ^ 2 = δ^2 * spread d := by
  rw [strength,mul_pow,Real.sq_sqrt spread_nn]

theorem action {δ : ℝ} (p : 0 < δ) :
    strength δ d * interval δ d = productTarget d := by
  have k : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have e : (1-(1/(d:ℝ))^2)/6 = spread d / (d:ℝ)^2 := by
    unfold spread;field_simp
  rw [productTarget,e,Real.sqrt_div spread_nn,Real.sqrt_sq k.le,strength,interval]
  field_simp

theorem time_price :
    Tendsto productTarget atTop (𝓝 (2*π * √(1/6))) := by
  have g := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub (g.pow 2)).div_const 6).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  exact h.const_mul _

theorem floor_action : π / √2 ≤ productTarget 2 := by
  rw [productTarget]
  rw [Nat.cast_ofNat]
  have p : 0 < √2 := by positivity
  have e : √((1-(1/(2:ℝ))^2)/6) * √2 = 1/2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ p]
  nlinarith only [congrArg (π * ·) e]

omit [NeZero d] in
theorem price_positive (p : 2 ≤ d) : π / √2 ≤ productTarget d := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast p
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h
  apply floor_action.trans
  rw [productTarget,productTarget,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀
      (by positivity) t 2) 1) (by norm_num))) (by positivity)

end ClockNetwork.Witness
