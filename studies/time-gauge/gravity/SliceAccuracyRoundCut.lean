import SliceAccuracyVarianceBase
import SliceBranchSharpBase

/-! # Replacing one self-adjoint effect by its half-threshold projection -/
noncomputable section
namespace ADM.Slice.Accuracy.Round
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {A : Op E}
open Branch.Sharp

/-- Ties are assigned to the upper part of the spectrum. -/
def snap (A : Op E) : Op E := cut (A+A-1)

theorem snap_projection (A : Op E) : IsStarProjection (snap A) :=
  cut_projection _

theorem snap_norm (A : Op E) : ‖snap A‖ ≤ 1 := cut_norm _

private theorem reflection (A : Op E) (h : IsStarProjection A) (x : E) :
    ‖(A+A-1) x‖ = ‖x‖ := by
  let S := A+A-1
  have hs : IsSelfAdjoint S :=
    (h.isSelfAdjoint.add h.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have he : S*S = 1 := by
    have hid : A*A = A := h.isIdempotentElem
    simp only [S,mul_sub,sub_mul,mul_add,add_mul,one_mul,mul_one,hid]
    abel
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hp : ⟪S x,S x⟫_ℂ = ⟪x,S (S x)⟫_ℂ := hs.isSymmetric x (S x)
  rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.one_apply] at hp
  calc
    _ = (⟪S x,S x⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
    _ = _ := by rw [hp]; exact inner_self_eq_norm_sq (𝕜:=ℂ) _

private theorem lower (h : IsSelfAdjoint A) (x : E) :
    ‖x‖ ≤ ‖((cut A + cut A - 1) + A) x‖ := by
  have hp : 0 ≤ (⟪(cut A + cut A - 1) x,A x⟫_ℂ).re := by
    rw [show cut A + cut A - 1 = cut A - (1 - cut A) by abel,
      ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    exact sub_nonneg.mpr ((complement_nonpos h x).trans (cut_nonneg h x))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ContinuousLinearMap.add_apply,norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,
    reflection _ (cut_projection A)]
  linarith only [hp,sq_nonneg ‖A x‖]

/-- Uniform rounding estimate. This vector inequality also preserves the
kernel of the original operator. -/
theorem snap_point (h : IsSelfAdjoint A) (x : E) :
    ‖(snap A-A) x‖ ≤ 2 * ‖(A-A*A) x‖ := by
  have hs : IsSelfAdjoint (A+A-1) := (h.add h).sub (IsSelfAdjoint.one _)
  have hc : snap A * A + snap A * A = A * snap A + A * snap A := by
    have e : snap A * (A+A-1) = (A+A-1) * snap A := (cut_commute hs).eq
    rwa [mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,sub_left_inj] at e
  have he : ((snap A+snap A-1)+(A+A-1)) * (snap A-A) = (A-A*A)+(A-A*A) := by
    have hi : snap A * snap A = snap A := (snap_projection A).isIdempotentElem
    simp only [mul_sub,add_mul,sub_mul,one_mul,hi,hc]
    abel
  have hl := lower hs ((snap A-A) x)
  change ‖(snap A-A) x‖ ≤ ‖((snap A+snap A-1)+(A+A-1)) ((snap A-A) x)‖ at hl
  rwa [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.add_apply,
    ← two_smul ℝ,norm_smul,Real.norm_ofNat] at hl

theorem snap_close (h : IsSelfAdjoint A) : ‖snap A-A‖ ≤ 2 * ‖A-A*A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [mul_assoc]
  exact (snap_point h x).trans (mul_le_mul_of_nonneg_left ((A-A*A).le_opNorm x)
    (by norm_num))

#print axioms snap_projection
#print axioms snap_point
#print axioms snap_close
end ADM.Slice.Accuracy.Round
