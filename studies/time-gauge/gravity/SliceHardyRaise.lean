import SliceHardySpatial

/-! # Failure of the induced inverse identity after positive-energy compression -/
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


variable (b : Gauge u) (q : Launch u a j p T ε γ)

theorem wrong_raise (ht : |t| ≤ T/2) (x : X) :
    reduce (raisedSpatial b (segment q) q.duration t x) *
      reduce (spatial b (segment q) q.duration t x) ≠ 1 := by
  intro h
  have he := entry_invariant (spatial_definite b (segment q) q.duration t x)
    (spatial_adjoint b (segment q) q.duration t x)
    (spatial_mul_raisedSpatial b (segment q) q.duration t x) h
  apply trace_leaks s q.duration t
  rw [trace_eq q b ht x]
  apply ContinuousLinearMap.ext
  intro y
  rw [leak,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  apply sub_eq_zero.mpr
  simp only [← Complex.coe_smul,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  simp only [spatial_apply] at he
  simp only [he]

#print axioms wrong_raise

end Hardy

end ADM.Slice
