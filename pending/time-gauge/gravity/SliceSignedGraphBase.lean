import SliceSignedPlaneBase
import SliceEndpointGeometryBase
import SliceConeRecoverBase

/-! # A signed characteristic plane of an arbitrary common jet -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {F : Ω → Frame} {z : Jet} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)

private def graphLinear : (ℝ × ℝ) →ₗ[ℝ] C(Ω,ℝ) where
  toFun v := ⟨fun ξ =>
    i v (pull (F ξ₀) z ((F ξ).n z)) / timeForm (F ξ₀) z ((F ξ).n z),
    ((i v).continuous.comp ((pull (F ξ₀) z).continuous.comp (H.normal_slice hz))).div
      ((timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz))
      (fun ξ => timeForm_ne (hz ξ₀) (hz ξ))⟩
  map_add' v w := by
    ext ξ
    simp only [map_add,ContinuousLinearMap.add_apply,ContinuousMap.coe_mk,
      ContinuousMap.add_apply,add_div]
  map_smul' t v := by
    ext ξ
    simp only [map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.coe_mk,
      ContinuousMap.smul_apply,smul_eq_mul,mul_div_assoc,RingHom.id_apply]

private def graphRight (v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] C(Ω,ℝ) where
  toFun w := ⟨fun ξ => i v ((F ξ).up z (i w)) / (timeForm (F ξ₀) z ((F ξ).n z))^2,
    ((i v).continuous.comp (up_continuous H hz ξ₀ (i w))).div
      (((timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)).pow 2)
      (fun ξ => pow_ne_zero _ (timeForm_ne (hz ξ₀) (hz ξ)))⟩
  map_add' v w := by
    ext ξ
    simp only [map_add,ContinuousMap.coe_mk,ContinuousMap.add_apply,add_div]
  map_smul' t v := by
    ext ξ
    simp only [map_smul,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
      smul_eq_mul,mul_div_assoc,RingHom.id_apply]

private def graphBilinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →L[ℝ] C(Ω,ℝ) where
  toFun v := (graphRight H hz ξ₀ i v).toContinuousLinearMap
  map_add' v w := by
    refine ContinuousLinearMap.ext fun t => ContinuousMap.ext fun ξ => ?_
    let a := (F ξ).up z (i t)
    let b := (timeForm (F ξ₀) z ((F ξ).n z))^2
    change i (v+w) a / b = i v a / b + i w a / b
    rw [map_add,ContinuousLinearMap.add_apply,add_div]
  map_smul' t v := by
    refine ContinuousLinearMap.ext fun w => ContinuousMap.ext fun ξ => ?_
    let a := (F ξ).up z (i w)
    let b := (timeForm (F ξ₀) z ((F ξ).n z))^2
    change i (t • v) a / b = t * (i v a / b)
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_div_assoc]

/-- This plane records the signed normal coefficient, tangent drift and
inverse spatial metric in the reference frame. -/
def graph : Plane Ω where
  r := ⟨fun ξ => timeForm (F ξ₀) z ((F ξ).n z),
    (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)⟩
  ne := fun ξ => timeForm_ne (hz ξ₀) (hz ξ)
  c := (graphLinear H hz ξ₀ i).toContinuousLinearMap
  M := (graphBilinear H hz ξ₀ i).toContinuousLinearMap
  symm v w ξ := congrArg
    (fun x => x / (timeForm (F ξ₀) z ((F ξ).n z))^2) (up_symm (hz ξ) (i v) (i w))
  pos v hv ξ := div_pos (directional_pos (hz ξ)
    (show i v ≠ 0 from fun he => hv (hi (he.trans (map_zero i).symm))))
    (sq_pos_of_ne_zero (timeForm_ne (hz ξ₀) (hz ξ)))

theorem graph_r (ξ : Ω) :
    (graph H hz ξ₀ i hi).r ξ = timeForm (F ξ₀) z ((F ξ).n z) := rfl

theorem graph_c (v : ℝ × ℝ) (ξ : Ω) :
    (graph H hz ξ₀ i hi).c v ξ =
      i v (pull (F ξ₀) z ((F ξ).n z)) / timeForm (F ξ₀) z ((F ξ).n z) := rfl

theorem graph_M (v w : ℝ × ℝ) (ξ : Ω) :
    (graph H hz ξ₀ i hi).M v w ξ =
      i v ((F ξ).up z (i w)) / (timeForm (F ξ₀) z ((F ξ).n z))^2 := rfl

#print axioms graph
#print axioms graph_c
#print axioms graph_M
end ADM.Slice.Signed
