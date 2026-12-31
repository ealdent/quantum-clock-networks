import SliceNoiseState

/-! # Compression defects and initial intertwining errors -/
noncomputable section
namespace ADM.Slice.Leak
open Pair ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)
  {A B : Op F} {Y W : Op E}

/-- A single embedded-space error, without a compressed comparison at a second time. -/
def mismatch (A : Op F) (Y : Op E) : E →L[ℂ] F :=
  A ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L Y

omit [CompleteSpace E] [CompleteSpace F] in
theorem mismatch_apply (A : Op F) (Y : Op E) (x : E) :
    mismatch J A Y x = A (J x) - J (Y x) := rfl

theorem leak_eq (A : Op F) :
    leak J A = (1 - J.toContinuousLinearMap ∘L (J.toContinuousLinearMap†)) ∘L
      (A ∘L J.toContinuousLinearMap) := by
  ext x
  rfl

theorem defect (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (intrinsic J A) ∧ (∀ x : E, 0 ≤ (⟪x,intrinsic J A x⟫_ℂ).re) ∧
      ‖leak J A‖ ^ 2 = ‖intrinsic J A‖ := by
  refine ⟨?_,fun x => (intrinsic_state J ha x).symm ▸ sq_nonneg _,(intrinsic_norm J ha).symm⟩
  rw [← compress_variance J ha,isSelfAdjoint_iff',adjoint_comp,adjoint_adjoint]

/-- Pointwise Pythagoras separates the perpendicular component and the
    error of the compressed observable on the same input. -/
theorem mismatch_sq (A : Op F) (Y : Op E) (x : E) :
    ‖mismatch J A Y x‖^2 = ‖leak J A x‖^2 + ‖(Y - compress J A) x‖^2 := by
  have hv : mismatch J A Y x = leak J A x + J ((compress J A - Y) x) := by
    change A (J x) - J (Y x) = A (J x) - J (compress J A x) + J (compress J A x - Y x)
    rw [map_sub]
    abel
  have ho : ⟪leak J A x, J ((compress J A - Y) x)⟫_ℂ = 0 := by
    change ⟪leak J A x, J.toContinuousLinearMap _⟫_ℂ = 0
    rw [← adjoint_inner_left,leak_orthogonal,inner_zero_left]
  simp only [hv,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,J.norm_map]
  rw [sub_apply,sub_apply,norm_sub_rev (compress J A x)]

theorem mismatch_bounds (A : Op F) (Y : Op E) :
    ‖leak J A‖ ≤ ‖mismatch J A Y‖ ∧ ‖Y - compress J A‖ ≤ ‖mismatch J A Y‖ := by
  constructor
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    refine le_trans ?_ ((mismatch J A Y).le_opNorm x)
    nlinarith only [mismatch_sq J A Y x,sq_nonneg ‖(Y - compress J A) x‖,
      norm_nonneg (mismatch J A Y x)]
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    refine le_trans ?_ ((mismatch J A Y).le_opNorm x)
    nlinarith only [mismatch_sq J A Y x,sq_nonneg ‖leak J A x‖,
      norm_nonneg (mismatch J A Y x)]

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_comp_iso (A : Op F) : ‖A ∘L J.toContinuousLinearMap‖ ≤ ‖A‖ :=
  (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) J.norm_toContinuousLinearMap_le)

theorem norm_iso_adj_comp (C : E →L[ℂ] F) : ‖(J.toContinuousLinearMap†) ∘L C‖ ≤ ‖C‖ := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) J.norm_toContinuousLinearMap_le

theorem norm_compress (A : Op F) : ‖compress J A‖ ≤ ‖A‖ :=
  (norm_iso_adj_comp J _).trans (norm_comp_iso J A)

theorem norm_leak (A : Op F) : ‖leak J A‖ ≤ ‖A‖ := by
  refine (mismatch_bounds J A 0).1.trans ?_
  simpa only [mismatch,comp_zero,sub_zero] using norm_comp_iso J A

theorem defect_bound (ha : IsSelfAdjoint A) (Y : Op E) :
    ‖intrinsic J A‖ ≤ ‖mismatch J A Y‖^2 := by
  rw [intrinsic_norm J ha]
  exact pow_le_pow_left₀ (norm_nonneg _) (mismatch_bounds J A Y).1 _

#print axioms leak_eq
#print axioms defect
#print axioms mismatch_sq
#print axioms mismatch_bounds
#print axioms norm_compress
#print axioms norm_leak
#print axioms defect_bound
end ADM.Slice.Leak
