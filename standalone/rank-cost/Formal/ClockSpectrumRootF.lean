import Formal.ClockSpectrumIntervals

/-!
Roots of the cubic with all three penalties active. Its last
root is the largest eigenvalue.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r5 := locate p5 402264811881124 (by unfold p5; fun_prop)
  (by norm_num [leftEnd,p5])
def r11 := locate p5 1680449195025342 (by unfold p5; fun_prop)
  (by norm_num [leftEnd,p5])
def r27 := locate p5 5917285993093533 (by unfold p5; fun_prop)
  (by norm_num [leftEnd,p5])

theorem roots5 :
    (∀ t, p5 t=0 ↔ t=r5.value ∨ t=r11.value ∨ t=r27.value) ∧
    r5.value+r11.value+r27.value = 8 ∧
    r5.value^2+r11.value^2+r27.value^2 = 38 := by
  have k : q3 (-8) 13 (-4) = p5 := by
    funext t
    unfold q3 p5
    ring
  have g := degree_three (-8) 13 (-4)
    r5.value r11.value r27.value
    (earlier r5 r11 (by decide))
    (earlier r11 r27 (by decide))
    (by rw [k]; exact r5.zero)
    (by rw [k]; exact r11.zero)
    (by rw [k]; exact r27.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
