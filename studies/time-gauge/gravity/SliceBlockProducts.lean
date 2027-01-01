import SliceBlockCovariance

/-! # Ordered products, compression and the exact cancellation test -/
noncomputable section
namespace ADM.Slice.Block
open Pair ContinuousLinearMap
open Reduction (Fixed Moves)
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {U : X → F →ₗᵢ[ℂ] F}

variable [CompleteSpace E] [CompleteSpace F]
  {G H : Op E} {B C : E →L[ℂ] F}

theorem excess (G : Op E) (B : E →L[ℂ] F) (v : E) :
    ‖A G B (J E F v) - J E F (G v)‖ = ‖B v‖ := by
  rw [A_J]
  change ‖join (G v - G v) (B v - 0)‖ = _
  rw [sub_self,sub_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [join_sq]

theorem excess_sq (G : Op E) (B : E →L[ℂ] F) (v : E) :
    ‖A G B (J E F v)‖^2 = ‖G v‖^2 + ‖B v‖^2 := by
  rw [A_J,join_sq]

theorem product (G H : Op E) (B C : E →L[ℂ] F) :
    compress (J E F) (A G B * A H C) = G*H + (B†) ∘L C := by
  apply ContinuousLinearMap.ext
  intro v
  rw [compress_apply,mul_apply,A_J,J_adj]
  rfl

theorem variance (G : Op E) (B : E →L[ℂ] F) :
    intrinsic (J E F) (A G B) = (B†) ∘L B := by
  rw [intrinsic,sq,product,compression,sq,add_sub_cancel_left]

theorem comm (G H : Op E) (B C : E →L[ℂ] F) :
    compress (J E F) (A G B * A H C - A H C * A G B) =
      (G*H-H*G) + ((B†) ∘L C - (C†) ∘L B) := by
  rw [map_sub,product,product]
  abel

theorem comm_iff :
    compress (J E F) (A G B * A H C - A H C * A G B) = 0 ↔
      ∀ v w, ⟪B v,C w⟫_ℂ - ⟪C v,B w⟫_ℂ = -⟪v,(G*H-H*G) w⟫_ℂ := by
  rw [comm,add_eq_zero_iff_neg_eq]
  constructor
  · intro h v w
    have he := congrArg (fun K : Op E => ⟪v,K w⟫_ℂ) h.symm
    simpa only [sub_apply,comp_apply,inner_sub_right,adjoint_inner_right,
      neg_apply,inner_neg_right] using he
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro v
    simp only [neg_apply,sub_apply,comp_apply,inner_sub_right,adjoint_inner_right,
      inner_neg_right]
    simpa only [sub_apply,inner_sub_right] using (h v w).symm

theorem comm_zero (h : ∀ v w, ⟪B v,C w⟫_ℂ - ⟪C v,B w⟫_ℂ = -⟪v,(G*H-H*G) w⟫_ℂ) :
    compress (J E F) (A G B * A H C - A H C * A G B) = 0 := comm_iff.mpr h

/-- A noncommuting reduced product requires a definite off-diagonal cost. -/
theorem size (h : compress (J E F) (A G B * A H C - A H C * A G B) = 0) :
    ‖G*H-H*G‖ ≤ 2*‖B‖*‖C‖ := by
  rw [comm,add_eq_zero_iff_eq_neg] at h
  rw [h,norm_neg]
  refine (norm_sub_le _ _).trans ((add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)).trans ?_)
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

#print axioms excess_sq
#print axioms product
#print axioms variance
#print axioms comm_zero
#print axioms size
end ADM.Slice.Block
