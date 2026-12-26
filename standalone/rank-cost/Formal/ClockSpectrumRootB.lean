import Formal.ClockSpectrumIntervals

/-!
Roots of the cubic from the device penalty alone. The lowest one
is the preparation gap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r1 := locate p1 133801737490977 (by unfold p1; fun_prop)
  (by norm_num [leftEnd,p1])
def r17 := locate p1 3210755880959191 (by unfold p1; fun_prop)
  (by norm_num [leftEnd,p1])
def r23 := locate p1 4655442381549830 (by unfold p1; fun_prop)
  (by norm_num [leftEnd,p1])

theorem roots1 :
    (∀ t, p1 t=0 ↔ t=r1.value ∨ t=r17.value ∨ t=r23.value) ∧
    r1.value+r17.value+r23.value = 8 ∧
    r1.value^2+r17.value^2+r23.value^2 = 32 := by
  have k : q3 (-8) 16 (-2) = p1 := by
    funext t
    unfold q3 p1
    ring
  have g := degree_three (-8) 16 (-2)
    r1.value r17.value r23.value
    (earlier r1 r17 (by decide))
    (earlier r17 r23 (by decide))
    (by rw [k]; exact r1.zero)
    (by rw [k]; exact r17.zero)
    (by rw [k]; exact r23.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
