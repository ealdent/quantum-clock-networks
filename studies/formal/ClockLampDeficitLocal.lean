import Formal.ClockLampDeficitIdentity

/-!
At each row take the residual for the smaller of the two
intensities. A tie gives the same squared shortfall with
either choice.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {w m : ℝ} {l u v : ℂ}

def failed (w m : ℝ) (l u v : ℂ) :=
  if Complex.normSq u ≤ Complex.normSq v then LampDeficit.residual w m l u v
  else LampDeficit.residual w m (conj l) v u

def penalty (w m : ℝ) (l u v : ℂ) :=
  Complex.normSq (failed w m l u v) / (2*m*(w+m))

theorem nonnegative (e : 0 < m) (h : 0 ≤ w) (l u v : ℂ) : 0 ≤ penalty w m l u v :=
  div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem vanishes (e : 0 < m) (h : 0 ≤ w) :
    penalty w m l u v = 0 ↔ failed w m l u v = 0 := by
  rw [penalty,div_eq_zero_iff,or_iff_left (by positivity),Complex.normSq_eq_zero]

theorem row (m2 : m^2 = w^2 - Complex.normSq l) (u v : ℂ) :
    Complex.normSq (failed w m l u v) =
      (w+m)*(major w l u v - m*|Complex.normSq u - Complex.normSq v|) := by
  unfold failed
  split
  next g =>
    rw [identity m2,abs_of_nonpos (sub_nonpos.mpr g)]
    ring
  next g =>
    have d : m^2 = w^2 - Complex.normSq (conj l) := by rw [Complex.normSq_conj,m2]
    rw [identity d,swapped,abs_of_pos (sub_pos.mpr (not_le.mp g))]
    ring

theorem local_gap (e : 0 < m) (h : 0 ≤ w) (m2 : m^2 = w^2 - Complex.normSq l) (u v : ℂ) :
    penalty w m l u v + |Complex.normSq u - Complex.normSq v|/2 =
      major w l u v / (2*m) := by
  rw [penalty,row m2]
  field_simp
  ring

end ClockNetwork.LampDeficit
