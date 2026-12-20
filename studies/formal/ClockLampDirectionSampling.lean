import Formal.ClockLampDirectionRadians
import Formal.ClockLampDirectionOffsets

/-!
There is no aliasing on the fourteen lines at scaled step
864/125. The Fourier coefficients can therefore be recovered
from fourteen real samples, independently of the time origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def Resolved (a h : ℝ) := Set.InjOn (fun e => rotation (frequency a e) h) lines

theorem representative (p : a*h = 864/125) (e : Edge) :
    rotation (frequency a e) h = rotation (angle e) 1 := by
  have g : rotation ((turns e:ℝ)*(2*Real.pi)) 1 = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (turns e) using 1
    unfold rotation
    push_cast
    congr 1
    ring
  have w : frequency a e * h = (angle e+(turns e:ℝ)*(2*Real.pi))*1 := by
    rw [angle,sub_add_cancel,mul_one,← p,frequency]
    ring
  rw [← mul_one (rotation (angle e) 1),← g,← Density.add,rotation,rotation,w]

theorem resolved (p : a*h = 864/125) : Resolved a h := by
  intro i l j r e
  change rotation (frequency a i) h = rotation (frequency a j) h at e
  rw [representative p,representative p] at e
  have d : rotation (angle i - angle j) 1 = 1 := by
    rw [Density.sub,e,← Density.add]
    simp [rotation]
  obtain ⟨k,g⟩ := LampReturn.cycle d
  have t : k = 0 := by
    rcases lt_trichotomy k 0 with b|b|b
    · have v : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith only [g,radian i l,radian j r,mul_le_mul_of_nonneg_right v
        (show 0 ≤ 2*Real.pi by positivity)]
    · exact b
    have v : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [g,radian i l,radian j r,mul_le_mul_of_nonneg_right v
      (show 0 ≤ 2*Real.pi by positivity)]
  rw [t,Int.cast_zero,zero_mul,mul_one] at g
  exact angle_injective l r (sub_eq_zero.mp g)

end ClockNetwork.LampDirection
