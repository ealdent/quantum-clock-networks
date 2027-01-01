import SliceDirectCorrectionPencil
import SliceReadingCenter

/-! # Rigidity includes every controlled geometric reading -/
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


theorem Correction.read (hc : Correction (atlasBundle b q hT) h A B) (hh : h ≠ 0)
    {Y : Op H} (hy : Fits (spacetime b q hT) (Family.tensor b q hT) t Y) :
    Commute (A (horizontal t)) Y ∧ ∀ k, Commute (B k (horizontal t)) Y :=
  ⟨hy.central fun x v w => (hc.commute hh t x v w).1,
   fun k => hy.central fun x v w => (hc.commute hh t x v w).2 k⟩

theorem Correction.weak (hc : Correction (atlasBundle b q hT) h A B) (hh : h ≠ 0)
    {Y : Op H} (hy : WeakFits (spacetime b q hT) (Family.tensor b q hT) t Y) :
    Commute (A (horizontal t)) Y ∧ ∀ k, Commute (B k (horizontal t)) Y :=
  ⟨hy.central fun x v w => (hc.commute hh t x v w).1,
   fun k => hy.central fun x v w => (hc.commute hh t x v w).2 k⟩

theorem Correction.shear_read {q : Launch u a j p T ε γ}
    (hc : Correction (atlasBundle b (segment q) q.duration) h A B)
    (hh : h ≠ 0) (ht : |t| ≤ T/2) :
    Commute (A (horizontal t)) (shear q t) ∧ ∀ k, Commute (B k (horizontal t)) (shear q t) :=
  hc.read hh (shear_fits q b ht)

#print axioms Correction.read
#print axioms Correction.weak
#print axioms Correction.shear_read

end Direct

end ADM.Slice
