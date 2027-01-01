import SliceDirectEinstein

/-! # Motion of the inverse tensor is forced by a covariant component -/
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


theorem local_inverse (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
    (x : X) (t : ℝ) :
    Family.tensor b q hT t x * tiltMatrix (spacetime b q hT t x) = 1 ∧
      tiltMatrix (spacetime b q hT t x) * Family.tensor b q hT t x = 1 := by
  have h0 : (0 : X) ∈ slopeBox := by
    refine ⟨le_rfl,fun i => ?_⟩
    change (0:ℝ) ≤ 2 * Real.pi
    positivity
  exact (onBox b q hT x t).inverse 0 h0

theorem inverse_ne (b : Gauge u) (q : Launch u a j p T ε γ) (x : X)
    (hr : |r| ≤ T/2) (ht : |t| ≤ T/2) (hrt : r < t) :
    ∃ i k : TiltIndex, tiltMatrix (spacetime b (segment q) q.duration r x) i k ≠
      tiltMatrix (spacetime b (segment q) q.duration t x) i k := by
  by_contra! he
  have hG := Matrix.ext he
  have hl := (local_inverse b (segment q) q.duration x r).1
  have hr' := (local_inverse b (segment q) q.duration x t).2
  rw [hG] at hl
  obtain ⟨i,k,hk⟩ := component_ne q b x hr ht hrt
  exact hk (congrArg (fun M : Block H => M (some i) (some k)) (left_inv_eq_right_inv hl hr'))

#print axioms local_inverse
#print axioms inverse_ne

end Hardy

end ADM.Slice
