import SliceSpatial
import SliceHardyClockLoss
import SliceDefinite
import SliceHardyBlockLeak

/-! # The trace of the horizontal three-metric cannot preserve the positive sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family
variable {x : X} {R : Surface}


theorem trace_leaks (s : ℝ) (hT : 0 < T) (t : ℝ) :
    leak embed (spatialTrace s hT t) ≠ 0 := by
  intro hz
  have hs : IsSelfAdjoint (spatialTrace s hT t) := Shift.view_selfAdjoint _ _ _ _
  have he : 0 < ‖intrinsic embed (spatialTrace s hT t)‖ := by
    rw [spatialTrace,Shift.view_eq]
    apply meter_leaks (r := -t) (t := T/2-t)
    change Signal.size s T (Family.cut T (T/2-t+t)) ≠ Signal.size s T (Family.cut T (-t+t))
    have hp : 0 < T/2 := by positivity
    rw [sub_add_cancel,neg_add_cancel,Family.cut_eq (r:=T/2) hT (by rw [abs_of_pos hp]),
      Family.cut_eq (r:=0) hT (by rw [abs_zero]; linarith),Signal.size,Signal.size,
      Fiber.clipped_eq (T:=T) (t:=T/2) (by rw [abs_of_pos hp]; linarith),
      Fiber.clipped_eq (T:=T) (t:=0) (by rw [abs_zero]; linarith)]
    exact fun h => by linarith [Real.exp_injective h]
  rw [intrinsic_norm embed hs,hz,norm_zero,zero_pow (by decide)] at he
  exact lt_irrefl _ he

theorem spatial_definite (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) (t : ℝ) (x : X) :
    Definite (spatial b q hT t x) :=
  definite_of_real _ _ (spatial_ae b q hT t x) (spatial_positive b q hT t x)

#print axioms trace_leaks
#print axioms spatial_definite

end Hardy

end ADM.Slice
