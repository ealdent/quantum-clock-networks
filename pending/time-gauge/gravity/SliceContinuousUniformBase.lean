import SliceMultiBase
import Mathlib.Analysis.Calculus.MeanValue

/-! # Jointly continuous families of normal fields on one common patch -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

/-- No differentiable structure on the parameter space is assumed. -/
structure SmoothFamily (F : Ω → Frame) : Prop where
  open_common : IsOpen (Multi.common F)
  normal : ContinuousOn (fun p : Ω × Jet => (F p.1).n p.2) (univ ×ˢ Multi.common F)
  derivative : ContinuousOn (fun p : Ω × Jet => fderiv ℝ (F p.1).n p.2)
    (univ ×ˢ Multi.common F)

open Classical in
/-- Outside the common patch, or in the absence of continuity at this jet,
use the zero continuous function. -/
def N (F : Ω → Frame) (μ : V →L[ℝ] ℝ) (z : Jet) : C(Ω,ℝ) :=
  if h : z ∈ Multi.common F ∧ Continuous (fun w => μ ((F w).n z)) then
    ⟨_,h.2⟩ else 0

theorem N_out (F : Ω → Frame) (μ : V →L[ℝ] ℝ) (hz : z ∉ Multi.common F) :
    N F μ z = 0 := by simp [N,hz]

namespace SmoothFamily
variable (h : SmoothFamily F) (μ : V →L[ℝ] ℝ)

include h in
theorem normal_slice (hz : z ∈ Multi.common F) :
    Continuous (fun w => (F w).n z) :=
  h.normal.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hz⟩)

include h in
theorem derivative_slice (hz : z ∈ Multi.common F) :
    Continuous (fun w => fderiv ℝ (F w).n z) :=
  h.derivative.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hz⟩)

include h in
theorem N_apply (hz : z ∈ Multi.common F) (w : Ω) :
    N F μ z w = μ ((F w).n z) := by
  rw [N,dif_pos ⟨hz,μ.continuous.comp (h.normal_slice hz)⟩]
  rfl

/-- The bounded tangent map lands in the continuous functions with the sup norm. -/
def dN (hz : z ∈ Multi.common F) : Jet →L[ℝ] C(Ω,ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => ⟨fun w => μ (fderiv ℝ (F w).n z d),
      μ.continuous.comp ((h.derivative_slice hz).clm_apply continuous_const)⟩
    map_add' := by intro a b; ext w; simp
    map_smul' := by intro r a; ext w; simp }

theorem dN_apply (hz : z ∈ Multi.common F) (d : Jet) (w : Ω) :
    h.dN μ hz d w = μ (fderiv ℝ (F w).n z d) := rfl

#print axioms N_apply
#print axioms dN_apply

end SmoothFamily
end ADM.Slice.ContinuousMeter
