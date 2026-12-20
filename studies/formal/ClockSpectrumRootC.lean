import Formal.ClockSpectrumIntervals

/-!
Roots of the quintic with exactly one source penalized and the
device aligned. Either choice of source gives this same list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r2 := locate p2 249963607467929 (by unfold p2; fun_prop)
  (by norm_num [leftEnd,p2])
def r8 := locate p2 1100234829727513 (by unfold p2; fun_prop)
  (by norm_num [leftEnd,p2])
def r13 := locate p2 2540353816304285 (by unfold p2; fun_prop)
  (by norm_num [leftEnd,p2])
def r18 := locate p2 3220447951934178 (by unfold p2; fun_prop)
  (by norm_num [leftEnd,p2])
def r24 := locate p2 4888999794566092 (by unfold p2; fun_prop)
  (by norm_num [leftEnd,p2])

theorem roots2 :
    (∀ t, p2 t=0 ↔ t=r2.value ∨ t=r8.value ∨ t=r13.value ∨ t=r18.value ∨ t=r24.value) ∧
    r2.value+r8.value+r13.value+r18.value+r24.value = 12 ∧
    r2.value^2+r8.value^2+r13.value^2+r18.value^2+r24.value^2 = 42 := by
  have k : q5 (-12) 51 (-92) 64 (-11) = p2 := by
    funext t
    unfold q5 p2
    ring
  have g := degree_five (-12) 51 (-92) 64 (-11)
    r2.value r8.value r13.value r18.value r24.value
    (earlier r2 r8 (by decide))
    (earlier r8 r13 (by decide))
    (earlier r13 r18 (by decide))
    (earlier r18 r24 (by decide))
    (by rw [k]; exact r2.zero)
    (by rw [k]; exact r8.zero)
    (by rw [k]; exact r13.zero)
    (by rw [k]; exact r18.zero)
    (by rw [k]; exact r24.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
