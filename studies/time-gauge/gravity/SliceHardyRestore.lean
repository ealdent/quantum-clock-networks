import SliceHardyRaise

/-! # The nonzero inverse defect vanishes on fixed boosted states -/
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


variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) (t : ℝ) (x : X)

theorem approx_raise (i j : Fin 3) :
    Approx ((reduce (raisedSpatial b q hT t x) * reduce (spatial b q hT t x)) i j)
      ((1 : Matrix (Fin 3) (Fin 3) (Op H)) i j) := by
  rw [← raisedSpatial_mul_spatial b q hT t x,Matrix.mul_apply,Matrix.mul_apply]
  exact Approx.sum _ fun k _ => (approx_compress (raisedSpatial_ae b q hT t x i k)).mul
    (approx_compress (spatial_ae b q hT t x k j))

theorem recovered_inverse (i j : Fin 3) (y : H) :
    Tendsto (fun n => ‖(reduce (raisedSpatial b q hT t x) *
      reduce (spatial b q hT t x) - 1) i j (lift n y)‖) atTop (𝓝 0) := by
  have he : Approx ((1 : Matrix (Fin 3) (Fin 3) (Op Space)) i j)
      ((1 : Matrix (Fin 3) (Fin 3) (Op H)) i j) := by
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq,Matrix.one_apply_eq]
      exact Approx.one
    · rw [Matrix.one_apply_ne hij,Matrix.one_apply_ne hij]
      exact Approx.zero
  have hk := ((approx_raise b q hT t x i j).sub he).norm_tendsto y
  simpa only [sub_self,ContinuousLinearMap.zero_apply,norm_zero,Matrix.sub_apply] using hk

#print axioms approx_raise
#print axioms recovered_inverse

end Hardy

end ADM.Slice
