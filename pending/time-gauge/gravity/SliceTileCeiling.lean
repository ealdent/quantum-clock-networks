import SliceTileTest
import SliceLocalFormExcess

/-! # A uniform bound on the response outside the physical sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair LocalAction.Torus
open Reduction (Fixed)
open scoped InnerProduct Real
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : ℝ → Op E} {J : E →ₗᵢ[ℂ] F} {T : X → F →ₗᵢ[ℂ] F}
  {A : ℝ → ℝ → X → Op F} {D M δ r t : ℝ} {x y : X}

open LocalForm ContinuousLinearMap

/-- The lift cost bounds precisely the component discarded by compression. -/
theorem Realizes.ceiling (h : Realizes J T A G D M)
    (hd : 0 < δ) (hu : δ ≤ 1) (ht : |t| ≤ D) (x : X) (v : E) :
    δ*‖A δ t x (J v) - J (G t v)‖ ≤ M * ‖v‖ := by
  have he : (J.toContinuousLinearMap†) (A δ t x (J v)) = G t v := by
    rw [← compress_apply,h.read hd hu ht]
  have hn : ‖A δ t x (J v) - J (G t v)‖ ≤ ‖A δ t x (J v)‖ := by
    nlinarith only [variance_cost he,sq_nonneg ‖G t v‖,norm_nonneg (A δ t x (J v))]
  have hh := (A δ t x).le_of_opNorm_le (h.bound hd hu t x) (J v)
  rw [J.norm_map] at hh
  calc
    _ ≤ δ * (M / δ * ‖v‖) := mul_le_mul_of_nonneg_left (hn.trans hh) hd.le
    _ = _ := by field_simp

theorem Realizes.excess (h : Realizes J T A G D M) (ht : |t| ≤ D) (v : E) :
    LocalForm.excess J G (output J A) M v t := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d hd hu
  exact h.ceiling hd hu ht 0 v
#print axioms Realizes.ceiling
#print axioms Realizes.excess

end Mesh

end ADM.Slice
