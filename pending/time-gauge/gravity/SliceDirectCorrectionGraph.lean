import SliceDirectCorrectionBase
import SliceDirectSpace
import SliceCouplingLocal

/-! # First order rigidity on a good part of a spacelike graph -/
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

open Family
variable {b : Gauge u} {q : Segment u a T ε γ} {hT : 0 < T}
  {x : X} {F : X → ℝ} {A : Surface → Op H} {B : Symbol.Channel → Surface → Op H}


theorem Correction.graph (hc : Correction (atlasBundle b q hT) h A B) (hh : h ≠ 0)
    (hg : Good (atlasBundle b q hT).patch {x} (slopeGraph F)) :
    Commute (A (slopeGraph F)) (graphProbe b q hT F x) ∧
    ∀ k, Commute (B k (slopeGraph F)) (graphProbe b q hT F x) := by
  have hf : ContDiffAt ℝ ∞ F x :=
    (hg.regular x (Finset.mem_singleton_self x)).self_of_nhds.fst
  refine Coupling.rigid_local (Q := graphProbe b q hT F) ?_ ?_ ?_ ?_
  · filter_upwards [good_near hg] with y hy k
    exact hc.matches_graph hh (atlas_models b q hT) (upper_bounds b q hT) hy k
  · exact fun y _ => spacetime_commute b q hT _ _ x y _ _ _ _
  · exact spacetime_self b q hT _ _ _ x
  · exact fun v => (graphProbe_cont b q hT hf).clm_apply continuousAt_const

#print axioms Correction.graph

end Direct

end ADM.Slice
