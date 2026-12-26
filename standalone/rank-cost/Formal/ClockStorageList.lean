import Formal.ClockStorageFactors

/-!
Choose three gaps relative to zero, then all but one difference
in each remaining family relative to its largest root.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

open Spectrum
def gaps : Fin 18 → ℝ :=
  ![r6.value,
    r15.value,
    r22.value,
    r1.value-r23.value,
    r17.value-r23.value,
    r2.value-r24.value,
    r8.value-r24.value,
    r13.value-r24.value,
    r18.value-r24.value,
    r3.value-r25.value,
    r9.value-r25.value,
    r14.value-r25.value,
    r19.value-r25.value,
    r4.value-r26.value,
    r10.value-r26.value,
    r20.value-r26.value,
    r5.value-r27.value,
    r11.value-r27.value]

theorem seen (i : Fin 18) : Seen (gaps i) := by
  fin_cases i
  · exact seen0 ((roots0.1 _).mpr (Or.inl rfl))
  · exact seen0 ((roots0.1 _).mpr (Or.inr (Or.inl rfl)))
  · exact seen0 ((roots0.1 _).mpr (Or.inr (Or.inr (rfl))))
  · exact seen1 ((roots1.1 _).mpr (Or.inl rfl))
  · exact seen1 ((roots1.1 _).mpr (Or.inr (Or.inl rfl)))
  · exact seen2 ((roots2.1 _).mpr (Or.inl rfl))
  · exact seen2 ((roots2.1 _).mpr (Or.inr (Or.inl rfl)))
  · exact seen2 ((roots2.1 _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  · exact seen2 ((roots2.1 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact seen3 ((roots3.1 _).mpr (Or.inl rfl))
  · exact seen3 ((roots3.1 _).mpr (Or.inr (Or.inl rfl)))
  · exact seen3 ((roots3.1 _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  · exact seen3 ((roots3.1 _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact seen4 ((roots4.1 _).mpr (Or.inl rfl))
  · exact seen4 ((roots4.1 _).mpr (Or.inr (Or.inl rfl)))
  · exact seen4 ((roots4.1 _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  · exact seen5 ((roots5.1 _).mpr (Or.inl rfl))
  · exact seen5 ((roots5.1 _).mpr (Or.inr (Or.inl rfl)))

theorem first_positive : 0 < gaps 0 := by
  change 0 < r6.value
  exact lt_of_lt_of_le (by norm_num [leftEnd]) r6.low

end ClockNetwork.Storage
