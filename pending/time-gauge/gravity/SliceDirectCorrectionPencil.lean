import SliceDirectCorrectionGraph
import SliceDirectCorrectionPlot
import SlicePencil

/-! # Every good horizontal event sees all metric components -/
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


theorem Correction.tip_graph (hc : Correction (atlasBundle b q hT) h A B) (hh : h ≠ 0)
    (t : ℝ) (x : X) :
    ∀ᶠ p in 𝓝 (0:X), let R := slopeGraph (tip t x p)
      let L := spacetime b q hT t x (tiltCovector p) (tiltCovector p)
      Commute (A R) L ∧ ∀ k, Commute (B k R) L := by
  have hg : Good (atlasBundle b q hT).patch {x} (slopeGraph (tip t x 0)) := by
    rw [tip_zero]
    exact common_good b q hT (parameter hT 0) {x} t
  filter_upwards [(tip_plot t x {x}).eventually_good hg] with p hp
  simpa only [graphProbe,tip_at,tip_slope] using hc.graph hh hp

theorem pencil {D : Surface → Op H} (t : ℝ)
    (ha : ∀ ψ : H, (fun R => D R ψ) ∈ full (atlasBundle b q hT) {x})
    (hm : ∀ᶠ p in 𝓝 (0:X), Commute (D (slopeGraph (tip t x p)))
      (spacetime b q hT t x (tiltCovector p) (tiltCovector p))) (v w : V) :
    Commute (D (horizontal t)) (spacetime b q hT t x v w) := by
  have hg : Good (atlasBundle b q hT).patch {x} (slopeGraph (tip t x 0)) := by
    rw [tip_zero]
    exact common_good b q hT (parameter hT 0) {x} t
  have hd := plot_continuous D ha (tip_plot t x {x}) hg
  rw [← tip_zero t x]
  exact tilt_pencil (A := fun p => D (slopeGraph (tip t x p)))
    (spacetime_symm b q hT t x) (fun s u => spacetime_self b q hT s u t x)
    (spacetime_commute b q hT t t x x) hd hm v w

theorem Correction.commute (hc : Correction (atlasBundle b q hT) h A B) (hh : h ≠ 0)
    (t : ℝ) (x : X) (v w : V) :
    Commute (A (horizontal t)) (spacetime b q hT t x v w) ∧
    ∀ k, Commute (B k (horizontal t)) (spacetime b q hT t x v w) := by
  have he := hc.tip_graph hh t x
  exact ⟨pencil t (hc.constants x (0,false)).1 (he.mono fun _ h => h.1) v w,
    fun k => pencil t (hc.constants x k).2 (he.mono fun _ h => h.2 k) v w⟩

#print axioms Correction.tip_graph
#print axioms pencil
#print axioms Correction.commute

end Direct

end ADM.Slice
