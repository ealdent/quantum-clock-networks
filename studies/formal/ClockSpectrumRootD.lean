import Formal.ClockSpectrumIntervals

/-!
Roots of the quintic with exactly one source and the initial
device penalized. Exchange of the sources still acts by symmetry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r3 := locate p3 294436312193889 (by unfold p3; fun_prop)
  (by norm_num [leftEnd,p3])
def r9 := locate p3 1239793886392751 (by unfold p3; fun_prop)
  (by norm_num [leftEnd,p3])
def r14 := locate p3 2574348885994646 (by unfold p3; fun_prop)
  (by norm_num [leftEnd,p3])
def r19 := locate p3 3664601232654922 (by unfold p3; fun_prop)
  (by norm_num [leftEnd,p3])
def r25 := locate p3 5226819682763789 (by unfold p3; fun_prop)
  (by norm_num [leftEnd,p3])

theorem roots3 :
    (∀ t, p3 t=0 ↔ t=r3.value ∨ t=r9.value ∨ t=r14.value ∨ t=r19.value ∨ t=r25.value) ∧
    r3.value+r9.value+r14.value+r19.value+r25.value = 13 ∧
    r3.value^2+r9.value^2+r14.value^2+r19.value^2+r25.value^2 = 49 := by
  have k : q5 (-13) 60 (-118) 91 (-18) = p3 := by
    funext t
    unfold q5 p3
    ring
  have g := degree_five (-13) 60 (-118) 91 (-18)
    r3.value r9.value r14.value r19.value r25.value
    (earlier r3 r9 (by decide))
    (earlier r9 r14 (by decide))
    (earlier r14 r19 (by decide))
    (earlier r19 r25 (by decide))
    (by rw [k]; exact r3.zero)
    (by rw [k]; exact r9.zero)
    (by rw [k]; exact r14.zero)
    (by rw [k]; exact r19.zero)
    (by rw [k]; exact r25.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
