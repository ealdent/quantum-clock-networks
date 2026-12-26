import Formal.ClockOffsetCapacity
import Formal.ClockNearbyLimit

/-!
Prescribe a positive bandwidth b, the scaled count dδ.
Rounding the ideal count up gives a strict positive
surplus when b is at most the available budget.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Real

def ticks (b δ : ℝ) := ⌈b / δ⌉₊

variable (b δ : ℝ) (hb : 0 < b) (h : 0 < δ)
include h

theorem enough_ticks : b ≤ (ticks b δ:ℝ) * δ :=
  (div_le_iff₀ h).mp (Nat.le_ceil _)

include hb
theorem round_ticks : (ticks b δ:ℝ) * δ < b+δ := by
  have k := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hb h).le) h)
  rwa [add_mul,div_mul_cancel₀ _ h.ne',one_mul] at k

theorem tick_pos : 0 < ticks b δ := by
  rw [ticks,Nat.lt_ceil,Nat.cast_zero]
  exact div_pos hb h

theorem reserve (q : Profile) (a : ℝ) :
    a*q.level-b < surplus q (ticks b δ) δ a ∧
      surplus q (ticks b δ) δ a ≤ a*q.level-b+δ := by
  have t : 1 ≤ ticks b δ := tick_pos b δ hb h
  rw [surplus,Nat.cast_sub t,Nat.cast_one]
  constructor <;> linarith [enough_ticks b δ h,round_ticks b δ hb h]

theorem price_interval (q : Profile) (a : ℝ) :
    (surplus q (ticks b δ) δ a - δ) * interval δ (ticks b δ) =
      a*q.level*interval δ (ticks b δ) - 2*π := by
  have t : 1 ≤ ticks b δ := tick_pos b δ hb h
  have w : (ticks b δ : ℝ) ≠ 0 := by exact_mod_cast (show ticks b δ ≠ 0 by omega)
  rw [surplus,Nat.cast_sub t,Nat.cast_one,interval]
  field_simp
  ring

end ClockNetwork.Offset
