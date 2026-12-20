import Formal.ClockLampLimitValue

/-!
Outward rounding for all input data and the two products in
the overlap formula.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate

theorem r2_bound : 43396528776/10^11 ≤ x₀ ∧ x₀ ≤ 43396528777/10^11 :=
  ⟨residue2.2.1.le,residue2.2.2.le⟩

theorem r8_bound : 45420392519/10^11 ≤ y₀ ∧ y₀ ≤ 45420392520/10^11 :=
  ⟨residue8.2.1.le,residue8.2.2.le⟩

theorem r13_bound : 412241247/10^11 ≤ mass 2 ∧ mass 2 ≤ 412241248/10^11 :=
  ⟨residue13.2.1.le,residue13.2.2.le⟩

theorem r18_bound : 8706059398/10^11 ≤ mass 3 ∧ mass 3 ≤ 8706059399/10^11 :=
  ⟨residue18.2.1.le,residue18.2.2.le⟩

theorem r24_bound : 2064778057/10^11 ≤ mass 4 ∧ mass 4 ≤ 2064778058/10^11 :=
  ⟨residue24.2.1.le,residue24.2.2.le⟩

theorem tail_bounds : 802287215/10^11 ≤ tailSq ∧ tailSq ≤ 802287216/10^11 := by
  obtain ⟨i,j,k⟩ := tail_pos
  have a := pow_le_pow_left₀ (by norm_num) r13_bound.1 2
  have b := pow_le_pow_left₀ (by norm_num) r18_bound.1 2
  have c := pow_le_pow_left₀ (by norm_num) r24_bound.1 2
  have d := pow_le_pow_left₀ i.le r13_bound.2 2
  have e := pow_le_pow_left₀ j.le r18_bound.2 2
  have f := pow_le_pow_left₀ k.le r24_bound.2 2
  unfold tailSq
  constructor <;> linarith

theorem weight_bounds : 4026499487/10^10 < weight (amplitudes 1 1) ∧
    weight (amplitudes 1 1) < 4026499489/10^10 := by
  have a := pow_le_pow_left₀ (by norm_num) r2_bound.1 2
  have b := pow_le_pow_left₀ (by norm_num) r8_bound.1 2
  have c := pow_le_pow_left₀ short.1.le r2_bound.2 2
  have d := pow_le_pow_left₀ short.2.2.1.le r8_bound.2 2
  rw [base_weight]
  constructor <;> linarith [tail_bounds]

theorem joint_bounds : 19710873709/10^11 ≤ x₀*y₀ ∧ x₀*y₀ ≤ 19710873711/10^11 := by
  have a := mul_le_mul r2_bound.1 r8_bound.1 (by norm_num) short.1.le
  have b := mul_le_mul r2_bound.2 r8_bound.2 short.2.2.1.le (by norm_num)
  constructor <;> linarith

end ClockNetwork.LampLimit
