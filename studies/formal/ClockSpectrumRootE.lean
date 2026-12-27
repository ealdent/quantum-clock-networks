import Formal.ClockSpectrumIntervals

/-!
Roots of the quartic with both sources penalized and the device
aligned. The omitted linear factor contributes the energy three.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r4 := locate p4 389500153058190 (by unfold p4; fun_prop)
  (by norm_num [leftEnd,p4])
def r10 := locate p4 1560144859190363 (by unfold p4; fun_prop)
  (by norm_num [leftEnd,p4])
def r20 := locate p4 3670842973049487 (by unfold p4; fun_prop)
  (by norm_num [leftEnd,p4])
def r26 := locate p4 5379512014701958 (by unfold p4; fun_prop)
  (by norm_num [leftEnd,p4])

theorem roots4 :
    (∀ t, p4 t=0 ↔ t=r4.value ∨ t=r10.value ∨ t=r20.value ∨ t=r26.value) ∧
    r4.value+r10.value+r20.value+r26.value = 11 ∧
    r4.value^2+r10.value^2+r20.value^2+r26.value^2 = 45 := by
  have k : q4 (-11) 38 (-44) 12 = p4 := by
    funext t
    unfold q4 p4
    ring
  have g := degree_four (-11) 38 (-44) 12
    r4.value r10.value r20.value r26.value
    (earlier r4 r10 (by decide))
    (earlier r10 r20 (by decide))
    (earlier r20 r26 (by decide))
    (by rw [k]; exact r4.zero)
    (by rw [k]; exact r10.zero)
    (by rw [k]; exact r20.zero)
    (by rw [k]; exact r26.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
