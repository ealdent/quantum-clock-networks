import SliceDirectTests
import SliceFamily
import SliceHorizontal
import SliceDirectKernel

/-! # The Einstein metric generating the deformations acts on the physical fiber -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}


def atlasBundle (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) : Bundle where
  F := Family.frames b q hT
  K := Family.band T
  p := Family.index T
  hp := Family.index_continuous T
  inside := Family.index_mem hT
  compact := Family.band_compact T
  opens := Family.frames_open b q hT
  smooth := Family.joint_n (Einstein.segmentFrame b q) (Family.cut_smooth hT)

theorem atlas_models (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) :
    Models (atlasBundle b q hT) (Family.upper b q hT) := fun _ _ _ _ _ => rfl

theorem atlas_covers (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
    (hh : h ≠ 0) (t : ℝ) :
    Covers (atlasBundle b q hT).patch t h (Family.spacetime b q hT) :=
  (atlas_models b q hT).covers (Family.upper_bounds b q hT) hh (Family.horizontal_mem b q hT t)

theorem atlas_connected (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
    (S : Finset X) (r t : ℝ) :
    Connected (atlasBundle b q hT).patch S (horizontal r) (horizontal t) := by
  apply Relation.EqvGen.rel
  exact ⟨horizontal,r,t,rfl,rfl,fun z _ =>
    ⟨Einstein.horizontal_plot S z,Family.common_good b q hT (Family.parameter hT 0) S z⟩⟩

theorem atlas_evaluation (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
    (hh : h ≠ 0) (S : Finset X) (r t : ℝ) :
    evaluate (atlasBundle b q hT) S h (horizontal r) =
      evaluate (atlasBundle b q hT) S h (horizontal t) :=
  evaluate_same hh (atlas_connected b q hT S r t)
#print axioms atlas_models
#print axioms atlas_covers
#print axioms atlas_connected
#print axioms atlas_evaluation

end Direct

end ADM.Slice
