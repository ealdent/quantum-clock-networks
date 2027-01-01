import SlicePairBase
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Compression at a fixed isometric embedding and its intrinsic noise -/
noncomputable section
namespace ADM.Slice
open scoped InnerProduct
open ContinuousLinearMap
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)

/-- Compression is a bounded linear map of the large-space observable. -/
def compress : (F →L[ℂ] F) →L[ℂ] (E →L[ℂ] E) :=
  (compL ℂ E F E (J.toContinuousLinearMap†)).comp
    ((compL ℂ E F F).flip J.toContinuousLinearMap)

theorem compress_apply (A : F →L[ℂ] F) (x : E) :
    compress J A x = (J.toContinuousLinearMap†) (A (J x)) := rfl

theorem compress_adjoint (A : F →L[ℂ] F) : (compress J A)† = compress J (A†) := by
  change ((J.toContinuousLinearMap†) ∘L (A ∘L J.toContinuousLinearMap))† = _
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint]
  rfl

theorem compress_selfAdjoint {A : F →L[ℂ] F} (h : IsSelfAdjoint A) :
    IsSelfAdjoint (compress J A) := by
  rw [isSelfAdjoint_iff',compress_adjoint,isSelfAdjoint_iff'.mp h]

/-- Operator norm differentiation commutes with fixed compression. -/
theorem compress_deriv {Y : ℝ → F →L[ℂ] F} {B : F →L[ℂ] F} {t : ℝ}
    (hd : HasDerivAt Y B t) :
    HasDerivAt (fun s => compress J (Y s)) (compress J B) t :=
  ((compress J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd

/-- Component of A J orthogonal to the embedded space. -/
def leak (A : F →L[ℂ] F) : E →L[ℂ] F :=
  A ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L compress J A

/-- Difference of the compressed second moment and the square of the first. -/
def intrinsic (A : F →L[ℂ] F) : E →L[ℂ] E :=
  compress J (A^2) - (compress J A)^2

theorem leak_orthogonal (A : F →L[ℂ] F) (x : E) :
    (J.toContinuousLinearMap†) (leak J A x) = 0 := by
  have hi : (J.toContinuousLinearMap†) ∘L J.toContinuousLinearMap = 1 :=
    J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map
  change (J.toContinuousLinearMap†) (A (J x) - J.toContinuousLinearMap (compress J A x)) = 0
  rw [map_sub,← comp_apply _ J.toContinuousLinearMap,hi,one_apply,compress_apply,sub_self]

theorem leak_product (A B : F →L[ℂ] F) :
    (leak J A)† ∘L leak J B =
      compress J (A† * B) - compress J (A†) * compress J B := by
  have h : (leak J A)† = (J.toContinuousLinearMap†) ∘L A† -
      (compress J A)† ∘L (J.toContinuousLinearMap†) := by
    rw [leak,map_sub,adjoint_comp,adjoint_comp]
  rw [h]
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply]
  rw [sub_apply,comp_apply,comp_apply,leak_orthogonal,map_zero,sub_zero]
  change (J.toContinuousLinearMap†) ((A†) (B (J x) - J (compress J B x))) = _
  rw [map_sub,map_sub]
  rfl

theorem compress_variance {A : F →L[ℂ] F} (ha : IsSelfAdjoint A) :
    (leak J A)† ∘L leak J A = intrinsic J A := by
  rw [leak_product,isSelfAdjoint_iff'.mp ha,intrinsic,sq,sq]

theorem intrinsic_norm {A : F →L[ℂ] F} (ha : IsSelfAdjoint A) :
    ‖intrinsic J A‖ = ‖leak J A‖^2 := by
  rw [← compress_variance J ha,norm_adjoint_comp_self,sq]

#print axioms compress_deriv
#print axioms leak_product
#print axioms compress_variance
#print axioms intrinsic_norm
end ADM.Slice
