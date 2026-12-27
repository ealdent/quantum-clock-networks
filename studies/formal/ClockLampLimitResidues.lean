import Formal.ClockLampLimitWeights

/-!
Each of the five cofactor ratios lies in a certified interval
of width 10⁻¹¹. The slopes alternate in sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate

theorem residue2 : HiddenBit.slope r2.value ≠ 0 ∧
    43396528776/10^11 < HiddenBit.fraction r2.value ∧ HiddenBit.fraction r2.value < 43396528777/10^11 := by
  have h := bounds r2.low r2.high
  norm_num [leftEnd] at h
  have p : 0 < HiddenBit.slope r2.value := by linarith
  exact ⟨p.ne',(lt_div_iff₀ p).mpr (by linarith),
    (div_lt_iff₀ p).mpr (by linarith)⟩

theorem residue8 : HiddenBit.slope r8.value ≠ 0 ∧
    45420392519/10^11 < HiddenBit.fraction r8.value ∧ HiddenBit.fraction r8.value < 45420392520/10^11 := by
  have h := bounds r8.low r8.high
  norm_num [leftEnd] at h
  have p : HiddenBit.slope r8.value < 0 := by linarith
  exact ⟨p.ne,(lt_div_iff_of_neg p).mpr (by linarith),
    (div_lt_iff_of_neg p).mpr (by linarith)⟩

theorem residue13 : HiddenBit.slope r13.value ≠ 0 ∧
    412241247/10^11 < HiddenBit.fraction r13.value ∧ HiddenBit.fraction r13.value < 412241248/10^11 := by
  have h := bounds r13.low r13.high
  norm_num [leftEnd] at h
  have p : 0 < HiddenBit.slope r13.value := by linarith
  exact ⟨p.ne',(lt_div_iff₀ p).mpr (by linarith),
    (div_lt_iff₀ p).mpr (by linarith)⟩

theorem residue18 : HiddenBit.slope r18.value ≠ 0 ∧
    8706059398/10^11 < HiddenBit.fraction r18.value ∧ HiddenBit.fraction r18.value < 8706059399/10^11 := by
  have h := bounds r18.low r18.high
  norm_num [leftEnd] at h
  have p : HiddenBit.slope r18.value < 0 := by linarith
  exact ⟨p.ne,(lt_div_iff_of_neg p).mpr (by linarith),
    (div_lt_iff_of_neg p).mpr (by linarith)⟩

theorem residue24 : HiddenBit.slope r24.value ≠ 0 ∧
    2064778057/10^11 < HiddenBit.fraction r24.value ∧ HiddenBit.fraction r24.value < 2064778058/10^11 := by
  have h := bounds r24.low r24.high
  norm_num [leftEnd] at h
  have p : 0 < HiddenBit.slope r24.value := by linarith
  exact ⟨p.ne',(lt_div_iff₀ p).mpr (by linarith),
    (div_lt_iff₀ p).mpr (by linarith)⟩

end ClockNetwork.LampLimit
