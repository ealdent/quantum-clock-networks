import TorusSharpClock
import TorusMovingPropagation

/-! # Two physical rate detectors for each metric shear -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Labels)
open Osgood (Detector TimeContinuous UniformZero Propagates clockK unitFrame packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (i : Fin 5)

/-- The natural unit-label force, evaluated before the √ℏ dilation of a packet test. -/
def velocityProbe (v : ℂ) (t : ℝ) : Detector where
  value := Clock.response β ρ w i v t
  cap := (Clock.response_cap ρ w).choose * ‖v‖
  bounded := (Clock.response_cap ρ w).choose_spec.2 β i v t
  measurable := by
    letI := AntiWick.Infinite.allMode_countable
    exact (Clock.response_cont β ρ w i v t).measurable
  invariant := slot_invariant (i:=i) (a:=v) (A:=clockK (unitFrame β) ρ w t)
    (Clock.response_deriv β ρ w i v t)

theorem velocityProbe_time (v : ℂ) : TimeContinuous (velocityProbe β ρ w i v) :=
  fun t _ he => Clock.response_time β ρ w i v t he

def velocityQ (t : ℝ) : Detector :=
  (velocityProbe β ρ w i Complex.I t).scale (Real.sqrt 2 / ρ.val / 2)

def velocityP (t : ℝ) : Detector :=
  (velocityProbe β ρ w i 1 t).scale (-(Real.sqrt 2 * ρ.val / 2))

theorem velocityQ_value (t : ℝ) (z : Labels) :
    (velocityQ β ρ w i t).value z =
      (Real.sqrt 2 / ρ.val / 2) * Clock.response β ρ w i Complex.I t z := rfl

theorem velocityP_value (t : ℝ) (z : Labels) :
    (velocityP β ρ w i t).value z =
      -(Real.sqrt 2 * ρ.val / 2) * Clock.response β ρ w i 1 t z := rfl

theorem velocityQ_cont (t : ℝ) : Continuous (velocityQ β ρ w i t).value :=
  continuous_const.mul (Clock.response_cont β ρ w i Complex.I t)

theorem velocityP_cont (t : ℝ) : Continuous (velocityP β ρ w i t).value :=
  continuous_const.mul (Clock.response_cont β ρ w i 1 t)

theorem velocityQ_time : TimeContinuous (velocityQ β ρ w i) :=
  (velocityProbe_time β ρ w i Complex.I).scale _

theorem velocityP_time : TimeContinuous (velocityP β ρ w i) :=
  (velocityProbe_time β ρ w i 1).scale _

#print axioms velocityProbe
#print axioms velocityQ_cont
#print axioms velocityP_cont
#print axioms velocityQ_time
#print axioms velocityP_time

end ADM.Quantum.Sharp.Free
