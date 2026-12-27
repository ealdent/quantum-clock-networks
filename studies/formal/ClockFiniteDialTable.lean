import Formal.ClockFiniteDialRange

/-!
Use the already isolated lower endpoints in units of 10⁻¹⁵.
At an integer level the extra upper unit is harmless. Round each
contribution to the time budget upwards in units of 10⁻⁹.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum

def lower : Fin 28 → ℕ :=
  ![0,133801737490977,249963607467929,294436312193889,
    389500153058190,402264811881124,829913513373966,1000000000000000,
    1100234829727513,1239793886392751,1560144859190363,1680449195025342,
    2000000000000000,2540353816304285,2574348885994646,2688892182534018,
    3000000000000000,3210755880959191,3220447951934178,3664601232654922,
    3670842973049487,4000000000000000,4481194304092015,4655442381549830,
    4888999794566092,5226819682763789,5379512014701958,5917285993093533]

theorem encloses (i : Fin 28) :
    leftEnd (lower i) ≤ levels i ∧ levels i ≤ leftEnd (lower i+1) := by
  fin_cases i
  · change leftEnd 0 ≤ 0 ∧ (0:ℝ) ≤ leftEnd (0+1)
    norm_num [leftEnd]
  · exact ⟨r1.low,r1.high⟩
  · exact ⟨r2.low,r2.high⟩
  · exact ⟨r3.low,r3.high⟩
  · exact ⟨r4.low,r4.high⟩
  · exact ⟨r5.low,r5.high⟩
  · exact ⟨r6.low,r6.high⟩
  · change leftEnd 1000000000000000 ≤ 1 ∧ (1:ℝ) ≤ leftEnd (1000000000000000+1)
    norm_num [leftEnd]
  · exact ⟨r8.low,r8.high⟩
  · exact ⟨r9.low,r9.high⟩
  · exact ⟨r10.low,r10.high⟩
  · exact ⟨r11.low,r11.high⟩
  · change leftEnd 2000000000000000 ≤ 2 ∧ (2:ℝ) ≤ leftEnd (2000000000000000+1)
    norm_num [leftEnd]
  · exact ⟨r13.low,r13.high⟩
  · exact ⟨r14.low,r14.high⟩
  · exact ⟨r15.low,r15.high⟩
  · change leftEnd 3000000000000000 ≤ 3 ∧ (3:ℝ) ≤ leftEnd (3000000000000000+1)
    norm_num [leftEnd]
  · exact ⟨r17.low,r17.high⟩
  · exact ⟨r18.low,r18.high⟩
  · exact ⟨r19.low,r19.high⟩
  · exact ⟨r20.low,r20.high⟩
  · change leftEnd 4000000000000000 ≤ 4 ∧ (4:ℝ) ≤ leftEnd (4000000000000000+1)
    norm_num [leftEnd]
  · exact ⟨r22.low,r22.high⟩
  · exact ⟨r23.low,r23.high⟩
  · exact ⟨r24.low,r24.high⟩
  · exact ⟨r25.low,r25.high⟩
  · exact ⟨r26.low,r26.high⟩
  · exact ⟨r27.low,r27.high⟩

def width (p : PairIndex) := lower p.1 - (lower p.2+1)
def rounding (p : PairIndex) := 3141592653589794000000000 / width p + 1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem bill : ∑ p ∈ labels, rounding p = 2498098455880 := by decide

end ClockNetwork.FiniteDial
