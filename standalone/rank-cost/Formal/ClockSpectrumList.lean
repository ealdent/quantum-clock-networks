import Formal.ClockSpectrumRootA
import Formal.ClockSpectrumRootB
import Formal.ClockSpectrumRootC
import Formal.ClockSpectrumRootD
import Formal.ClockSpectrumRootE
import Formal.ClockSpectrumRootF

/-!
Sorted spectrum in fixed index order. Disjoint rational intervals
separate all roots, including those of different factors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def levels : Fin 28 → ℝ :=
  ![0,r1.value,r2.value,r3.value,r4.value,
    r5.value,r6.value,1,r8.value,r9.value,
    r10.value,r11.value,2,r13.value,r14.value,
    r15.value,3,r17.value,r18.value,r19.value,
    r20.value,4,r22.value,r23.value,r24.value,
    r25.value,r26.value,r27.value]

theorem ordered : StrictMono levels := by
  rw [Fin.strictMono_iff_lt_succ]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,Fin.castSucc_succ,Fin.castSucc_zero,
    levels,Matrix.cons_val_succ,Matrix.cons_val_zero,and_true]
  repeat' apply And.intro
  · exact lt_of_lt_of_le (by norm_num [leftEnd]) r1.low
  · exact earlier r1 r2 (by decide)
  · exact earlier r2 r3 (by decide)
  · exact earlier r3 r4 (by decide)
  · exact earlier r4 r5 (by decide)
  · exact earlier r5 r6 (by decide)
  · exact r6.high.trans_lt (by norm_num [leftEnd])
  · exact lt_of_lt_of_le (by norm_num [leftEnd]) r8.low
  · exact earlier r8 r9 (by decide)
  · exact earlier r9 r10 (by decide)
  · exact earlier r10 r11 (by decide)
  · exact r11.high.trans_lt (by norm_num [leftEnd])
  · exact lt_of_lt_of_le (by norm_num [leftEnd]) r13.low
  · exact earlier r13 r14 (by decide)
  · exact earlier r14 r15 (by decide)
  · exact r15.high.trans_lt (by norm_num [leftEnd])
  · exact lt_of_lt_of_le (by norm_num [leftEnd]) r17.low
  · exact earlier r17 r18 (by decide)
  · exact earlier r18 r19 (by decide)
  · exact earlier r19 r20 (by decide)
  · exact r20.high.trans_lt (by norm_num [leftEnd])
  · exact lt_of_lt_of_le (by norm_num [leftEnd]) r22.low
  · exact earlier r22 r23 (by decide)
  · exact earlier r23 r24 (by decide)
  · exact earlier r24 r25 (by decide)
  · exact earlier r25 r26 (by decide)
  · exact earlier r26 r27 (by decide)

end ClockNetwork.Spectrum
