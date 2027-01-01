import SliceBlockBase

/-! # The symmetric block extension and its size -/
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

/-- The upper-right entry is the Hilbert adjoint, including for
infinite-dimensional spaces. -/
def A (G : Op E) (B : E →L[ℂ] F) : Op (Full E F) where
  toFun v := join (G v.ofLp.1 + (B†) v.ofLp.2) (B v.ofLp.1)
  map_add' v w := by
    change join (G (v.ofLp.1 + w.ofLp.1) + (B†) (v.ofLp.2 + w.ofLp.2))
      (B (v.ofLp.1+w.ofLp.1)) =
      join ((G v.ofLp.1 + (B†) v.ofLp.2) + (G w.ofLp.1 + (B†) w.ofLp.2))
        (B v.ofLp.1 + B w.ofLp.1)
    rw [map_add,map_add,map_add,add_add_add_comm]
  map_smul' c v := by
    change join (G (c • v.ofLp.1) + (B†) (c • v.ofLp.2)) (B (c • v.ofLp.1)) =
      join (c • (G v.ofLp.1 + (B†) v.ofLp.2)) (c • B v.ofLp.1)
    rw [map_smul,map_smul,map_smul,smul_add]
  cont := by
    unfold join
    fun_prop

theorem A_apply (G : Op E) (B : E →L[ℂ] F) (v : Full E F) :
    A G B v = join (G v.ofLp.1 + (B†) v.ofLp.2) (B v.ofLp.1) := rfl

theorem A_J (G : Op E) (B : E →L[ℂ] F) (v : E) :
    A G B (J E F v) = join (G v) (B v) := by
  change join (G v + (B†) 0) (B v) = _
  rw [map_zero,add_zero]

theorem self (hG : IsSelfAdjoint G) (B : E →L[ℂ] F) : IsSelfAdjoint (A G B) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  change ⟪G v.ofLp.1 + (B†) v.ofLp.2,w.ofLp.1⟫_ℂ + ⟪B v.ofLp.1,w.ofLp.2⟫_ℂ =
    ⟪v.ofLp.1,G w.ofLp.1 + (B†) w.ofLp.2⟫_ℂ + ⟪v.ofLp.2,B w.ofLp.1⟫_ℂ
  rw [inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right,
    ← adjoint_inner_right G, hG.adjoint_eq, add_right_comm]

theorem compression (G : Op E) (B : E →L[ℂ] F) :
    compress (J E F) (A G B) = G := by
  apply ContinuousLinearMap.ext
  intro x
  rw [compress_apply,A_J,J_adj]
  rfl

/-- An off-diagonal row and its adjoint together cost only one norm. -/
theorem bound_sharp (G : Op E) (B : E →L[ℂ] F) : ‖A G B‖ ≤ ‖G‖ + ‖B‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  have he : A G B v = J E F (G v.ofLp.1) + join ((B†) v.ofLp.2) (B v.ofLp.1) := by
    change join _ (B v.ofLp.1) = join _ ((0:F) + B v.ofLp.1)
    rw [zero_add]; rfl
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [LinearIsometry.norm_map]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left v.norm_fst_le (norm_nonneg _))
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [join_sq,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,add_comm]
    have hb := (B†).le_opNorm v.ofLp.2
    rw [LinearIsometryEquiv.norm_map] at hb
    simpa only [mul_pow] using add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v.ofLp.1) 2)
      (pow_le_pow_left₀ (norm_nonneg _) hb 2)

theorem bound (G : Op E) (B : E →L[ℂ] F) : ‖A G B‖ ≤ ‖G‖ + 2*‖B‖ :=
  (bound_sharp G B).trans (by linarith [norm_nonneg B])

#print axioms A_J
#print axioms self
#print axioms compression
#print axioms bound_sharp
end ADM.Slice.Block
