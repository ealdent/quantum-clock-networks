import Formal.ClockHiddenBitTriangle

/-!
Bound the first two lamp weights in the block with penalties
(0,1,0). Only rational endpoints and monotonicity of positive powers
are needed. The second residue is a ratio of two negative numbers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum
def slope (t : ℝ) := 5*t^4-48*t^3+153*t^2-184*t+64
def minor (t : ℝ) := t^4-11*t^3+41*t^2-59*t+24
def fraction (t : ℝ) := minor t / slope t

theorem first : 0 < slope r2.value ∧
    43/100 < fraction r2.value ∧ fraction r2.value < 44/100 := by
  have l : 249963/1000000 ≤ r2.value := (by norm_num [leftEnd] :
    (249963:ℝ)/1000000 ≤ leftEnd 249963607467929).trans r2.low
  have h : r2.value ≤ 249964/1000000 := r2.high.trans (by norm_num [leftEnd])
  have b (n : ℕ) := pow_le_pow_left₀ (by norm_num) l n
  have c (n : ℕ) := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 249963/1000000).trans l) h n
  have a : 0 < slope r2.value := by
    unfold slope
    linarith only [h,b 4,c 3,b 2]
  refine ⟨a,(lt_div_iff₀ a).mpr ?_,(div_lt_iff₀ a).mpr ?_⟩ <;>
    unfold slope minor <;> linarith only [l,h,b 2,b 3,b 4,c 2,c 3,c 4]

theorem second : slope r8.value < 0 ∧
    45/100 < fraction r8.value ∧ fraction r8.value < 46/100 := by
  have l : 1100234/1000000 ≤ r8.value := (by norm_num [leftEnd] :
    (1100234:ℝ)/1000000 ≤ leftEnd 1100234829727513).trans r8.low
  have h : r8.value ≤ 1100235/1000000 := r8.high.trans (by norm_num [leftEnd])
  have b (n : ℕ) := pow_le_pow_left₀ (by norm_num) l n
  have c (n : ℕ) := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1100234/1000000).trans l) h n
  have a : slope r8.value < 0 := by
    unfold slope
    linarith only [l,c 4,b 3,c 2]
  refine ⟨a,(lt_div_iff_of_neg a).mpr ?_,(div_lt_iff_of_neg a).mpr ?_⟩ <;>
    unfold slope minor <;> linarith only [l,h,b 2,b 3,b 4,c 2,c 3,c 4]

end ClockNetwork.HiddenBit
