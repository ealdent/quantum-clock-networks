import Formal.ClockReservoirTradeoff

/-!
For any target probability of a uniform fallback,
round the square-root length down. The extra endpoint
in the formulas covers the rounding error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (m : ℕ) [NeZero m] (δ : ℝ) (g : 0 < δ) (h : δ ≤ 1)
def target (m : ℕ) (δ : ℝ) := 10*(m:ℝ)/δ
def length (m : ℕ) (δ : ℝ) := ⌊Real.sqrt (target m δ)⌋₊
include g h

theorem target_large : 3 < Real.sqrt (target m δ) := by
  rw [Real.lt_sqrt (by norm_num),target,lt_div_iff₀ g]
  linarith only [size (m:=m),h]

theorem length_pos : 0 < length m δ := by
  apply Nat.floor_pos.mpr
  linarith [target_large m δ g h]

theorem rounded : target m δ ≤ scale (length m δ) ∧
    scale (length m δ) ≤ 2 * target m δ := by
  let x := Real.sqrt (target m δ)
  have a : x < step (length m δ) := Nat.lt_floor_add_one x
  have b : step (length m δ) ≤ x + 1 :=
    add_le_add (Nat.floor_le (Real.sqrt_nonneg (target m δ))) le_rfl
  have q : 3 < x := target_large m δ g h
  have e : x^2 = target m δ := Real.sq_sqrt (by unfold target;positivity)
  rw [scale,← e]
  constructor
  · nlinarith only [a,q]
  have j := pow_le_pow_left₀ (show 0 ≤ step (length m δ) by unfold step;positivity) b 2
  nlinarith only [j,q]

theorem tolerance : error (length m δ) m ≤ δ ∧
    δ * spread (length m δ) ≤ 5 * m / 7 := by
  let n := length m δ
  letI : NeZero n := ⟨(length_pos m δ g h).ne'⟩
  obtain ⟨a,t⟩ := rounded m δ g h
  rw [target,div_le_iff₀ g] at a
  rw [target,← mul_div_assoc,le_div_iff₀ g] at t
  constructor
  · apply le_of_mul_le_mul_right _ (step_positive n)
    exact (square_error n m).trans (a.trans_eq (mul_comm ..))
  have j := mul_le_mul_of_nonneg_right (variance_bound (length m δ)) g.le
  linarith only [j,t]

end ClockNetwork.Reservoir
