import SliceFluxDeformCurve

/-! # What it means for data to stay in the radiative kernel -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


def SilentData (T : R) (F : Data) : Prop := ∀ i, coefficient T i F = 0

variable {F : ℝ → Data} {G : Data}

theorem Velocity.stationary_iff (hv : Velocity F G) (h : Spacelike T) (N : R) :
    (∀ i, HasDerivAt (fun s : ℝ => GraphFlux.coefficient (T+s • N) i (F s)) 0 0) ↔
      SilentData T (G - rate T N (F 0)) := by
  constructor
  · exact fun hZ i => (hv.coefficient h N i).unique (hZ i)
  intro hs i
  simpa only [hs i] using hv.coefficient h N i

theorem Velocity.kernel (hv : Velocity F G) (h : Spacelike T) (N : R)
    (hz : ∀ᶠ s : ℝ in 𝓝 0, SilentData (T+s • N) (F s)) :
    SilentData T (G - rate T N (F 0)) := by
  apply (hv.stationary_iff h N).mp
  intro i
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (hz.mono fun _ hs => hs i)

#print axioms Velocity.stationary_iff
#print axioms Velocity.kernel
end ADM.Slice.GraphFlux
