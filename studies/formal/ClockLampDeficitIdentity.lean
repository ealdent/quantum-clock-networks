import Formal.ClockLampOrbitClock

/-!
The loss of an individual row is a squared amplitude. Its
average measures exactly the shortfall from the overlap
ceiling, including for physical time labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {w m : ℝ} {l u v : ℂ}

def major (w : ℝ) (l u v : ℂ) :=
  w*(Complex.normSq u + Complex.normSq v) - 2*(conj l * (u*conj v)).re

def residual (w m : ℝ) (l u v : ℂ) := ((w+m:ℝ):ℂ)*u - l*v

theorem identity (m2 : m^2 = w^2 - Complex.normSq l) (u v : ℂ) :
    Complex.normSq (LampDeficit.residual w m l u v) =
    (w+m)*(major w l u v + m*(Complex.normSq u - Complex.normSq v)) := by
  unfold LampDeficit.residual major
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,map_mul]
  have e : ((w+m:ℝ):ℂ)*u * (conj l * conj v) = ((w+m:ℝ):ℂ)*(conj l*(u*conj v)) := by ring
  rw [e,Complex.re_ofReal_mul]
  linear_combination Complex.normSq v * m2

theorem swapped (w : ℝ) (l u v : ℂ) : major w (conj l) v u = major w l u v := by
  have e : conj (conj l*(u*conj v)) = conj (conj l)*(v*conj u) := by
    rw [map_mul,map_mul,starRingEnd_self_apply (R:=ℂ) v,mul_comm (conj u)]
  unfold major
  rw [← e,Complex.conj_re,add_comm]

end ClockNetwork.LampDeficit
