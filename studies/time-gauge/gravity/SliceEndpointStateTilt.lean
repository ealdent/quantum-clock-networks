import SliceEndpointStateBase

/-! # Tilting states and the multiplicative domain of a zero-variance observable -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace State
variable {φ : Op E → ℝ} (h : State φ)
include h

theorem star_eq (V : Op E) : φ (star V) = φ V := by
  have he (x : E) : (⟪x,star V x⟫_ℂ).re = (⟪x,V x⟫_ℂ).re := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm,Complex.conj_re]
  have ha := h.pos (star V - V) fun x => by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,he,sub_self]
  have hb := h.pos (V - star V) fun x => by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,he,sub_self]
  rw [h.sub] at ha hb
  exact le_antisymm (sub_nonneg.mp hb) (sub_nonneg.mp ha)

theorem square (V : Op E) : 0 ≤ φ (star V * V) :=
  h.pos _ fun x => by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    have he : (⟪V x,V x⟫_ℂ).re = ‖V x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [he]
    exact sq_nonneg _

theorem null_left {C : Op E} (hc : IsSelfAdjoint C) (hn : φ (C*C) = 0) (V : Op E) :
    φ (C*V) = 0 := by
  have hb : φ (star V*C) = φ (C*V) := by
    simpa only [star_mul,(show star C = C from hc)] using h.star_eq (C*V)
  have hq (t : ℝ) :
      0 ≤ (0:ℝ)*(t*t) + (2*φ (C*V))*t + φ (star V*V) := by
    refine (h.square (t • C + V)).trans_eq ?_
    simp only [star_add,star_smul,star_trivial,(show star C = C from hc),add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,h.add,h.smul,hn,hb]
    ring
  have hz := discrim_le_zero hq
  rw [discrim] at hz
  nlinarith only [hz]

theorem factors {U : Op E} (hu : IsSelfAdjoint U) (hn : φ (U*U) = φ U * φ U)
    (V : Op E) :
    φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U := by
  have hc : IsSelfAdjoint (U - φ U • (1 : Op E)) := by
    simp only [IsSelfAdjoint,star_sub,(show star U = U from hu),star_smul,star_trivial,star_one]
  have hz : φ ((U - φ U • (1 : Op E)) * (U - φ U • (1 : Op E))) = 0 := by
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      h.sub,h.smul,h.one,hn]
    ring
  have he (W : Op E) : φ (U*W) = φ U * φ W := by
    have h₁ := h.null_left hc hz W
    rw [sub_mul,smul_mul_assoc,one_mul,h.sub,h.smul,sub_eq_zero] at h₁
    exact h₁
  refine ⟨he V,?_⟩
  rw [← h.star_eq (V*U),star_mul,(show star U = U from hu),he,h.star_eq,mul_comm]

omit h in
def tilt (φ : Op E → ℝ) (W : Op E) : Op E → ℝ := fun V => φ (W * V * W) / φ (W*W)

theorem tilted {W : Op E} (hw : IsSelfAdjoint W) (hz : 0 < φ (W*W)) :
    State (tilt φ W) where
  add U V := by simp only [tilt,mul_add,add_mul,h.add,add_div]
  smul a U := by simp only [tilt,mul_smul_comm,smul_mul_assoc,h.smul,mul_div_assoc]
  one := by rw [tilt,mul_one,div_self hz.ne']
  pos V hv := div_nonneg (h.pos _ fun x => by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← (show ⟪W x,V (W x)⟫_ℂ = ⟪x,W (V (W x))⟫_ℂ from hw.isSymmetric _ _)]
    exact hv _) hz.le

/-- A null denominator also kills every compressed expectation. -/
theorem sandwich_zero {W : Op E} (hw : IsSelfAdjoint W) (hz : φ (W*W) = 0)
    (V : Op E) : φ (W * V * W) = 0 := by
  rw [mul_assoc]
  exact h.null_left hw hz _

#print axioms factors
#print axioms tilted
#print axioms sandwich_zero
end State
end ADM.Slice.Endpoint
