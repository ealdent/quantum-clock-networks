import SliceHardyLoss

/-! # No single horizontal graph realizes either compressed tensor -/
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


variable (b : Gauge u) (q : Launch u a j p T ε γ) {f : Frame}
  {G : Pair.Field Space}

theorem no_inverse_dense (ht : |t| < T/2) :
    ¬ DenseReads (inverseReads (upperField (spacetime b (segment q) q.duration))) t := by
  intro hd
  obtain ⟨i,hi⟩ := upper_loss b q 0 ht
  exact hi.excludes (hd i i 0)

theorem no_lower_dense (ht : |t| < T/2) :
    ¬ DenseReads (metricReads (lowerField (Family.tensor b (segment q) q.duration))) t := by
  intro hd
  obtain ⟨i,hi⟩ := lower_loss b q 0 ht
  exact hi.excludes (hd i i 0)

theorem no_upper (ht : |t| < T/2) :
    ¬ Covers f t h (upperField (spacetime b (segment q) q.duration)) :=
  fun hc => no_inverse_dense b q ht hc.dense_inverse

theorem no_conormal (ht : |t| < T/2) :
    ¬ Compressed f t h (upperField (spacetime b (segment q) q.duration)) :=
  fun hc => no_inverse_dense b q ht hc.dense_inverse

theorem no_lower (ht : |t| < T/2) (hc : Covers f t h G) :
    ¬ LocalInverse G (lowerField (Family.tensor b (segment q) q.duration)) t :=
  fun hi => no_lower_dense b q ht (hc.dense_metric hi)

theorem no_lower_conormal (ht : |t| < T/2) (hc : Compressed f t h G) :
    ¬ LocalInverse G (lowerField (Family.tensor b (segment q) q.duration)) t :=
  fun hi => no_lower_dense b q ht (hc.dense_metric hi)

#print axioms no_inverse_dense
#print axioms no_lower_dense
#print axioms no_upper
#print axioms no_conormal
#print axioms no_lower
#print axioms no_lower_conormal

end Hardy

end ADM.Slice
