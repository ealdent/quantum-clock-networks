import Formal.ClockSpectrumIntervals

/-!
Isolate all roots of the cubic from the unpinned block and certify
both moments. Each interval has width 10⁻¹⁵.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def r6 := locate p0 829913513373966 (by unfold p0; fun_prop)
  (by norm_num [leftEnd,p0])
def r15 := locate p0 2688892182534018 (by unfold p0; fun_prop)
  (by norm_num [leftEnd,p0])
def r22 := locate p0 4481194304092015 (by unfold p0; fun_prop)
  (by norm_num [leftEnd,p0])

theorem roots0 :
    (∀ t, p0 t=0 ↔ t=r6.value ∨ t=r15.value ∨ t=r22.value) ∧
    r6.value+r15.value+r22.value = 8 ∧
    r6.value^2+r15.value^2+r22.value^2 = 28 := by
  have k : q3 (-8) 18 (-10) = p0 := by
    funext t
    unfold q3 p0
    ring
  have g := degree_three (-8) 18 (-10)
    r6.value r15.value r22.value
    (earlier r6 r15 (by decide))
    (earlier r15 r22 (by decide))
    (by rw [k]; exact r6.zero)
    (by rw [k]; exact r15.zero)
    (by rw [k]; exact r22.zero)
  rw [k] at g
  norm_num at g
  exact g

end ClockNetwork.Spectrum
