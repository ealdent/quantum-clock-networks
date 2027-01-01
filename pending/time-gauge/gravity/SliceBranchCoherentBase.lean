import SliceBranchPinchEstimate

/-! # Balanced relative phases and a phase-selective projection -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Pair
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A L : Op E} {x y u v : E} {ε : ℝ}

def plus (x y : E) : E := normalized (x+y)
def minus (x y : E) : E := normalized (x-y)

/-- Rank-one yes effect at a unit vector. Its no effect is the complement. -/
def select (u : E) : Op E := (innerSL ℂ u).smulRight u

omit [CompleteSpace E] in
@[simp] theorem select_apply (u v : E) : select u v = ⟪u,v⟫_ℂ • u := rfl

omit [CompleteSpace E] in
theorem select_fix (hu : ‖u‖ = 1) : select u u = u := by
  rw [select_apply,inner_self_eq_norm_sq_to_K,hu]
  simp

theorem select_projection (hu : ‖u‖ = 1) : IsStarProjection (select u) := by
  constructor
  · show select u * select u = select u
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_apply,select_apply u v,map_smul,select_fix hu]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪select u x,y⟫_ℂ = ⟪x,select u y⟫_ℂ
  rw [select_apply,select_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem select_born (hu : ‖u‖ = 1) (v : E) : born (select u) v = ‖⟪u,v⟫_ℂ‖^2 := by
  have hp := select_projection hu
  rw [projection_born hp.isSelfAdjoint hp.isIdempotentElem,select_apply,norm_smul,hu,mul_one]

theorem projection_norm (hp : IsStarProjection P) : ‖P‖ ≤ 1 := by
  apply P.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact projection_contract hp.isSelfAdjoint hp.isIdempotentElem x

private def mirror (P : Op E) : Op E := P+P-1

private theorem mirror_norm (hp : IsStarProjection P) : ‖mirror P‖ ≤ 1 := by
  apply (mirror P).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul,mirror,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),inner_add_right,RCLike.re_to_complex,Complex.add_re,
    ← two_smul ℝ (P x),norm_smul,Real.norm_ofNat]
  have h : (⟪x,P x⟫_ℂ).re = ‖P x‖^2 :=
    projection_born hp.isSelfAdjoint hp.isIdempotentElem x
  rw [h]
  exact le_of_eq (by ring)

/-- A sharp universal bound for the commutator of two orthogonal projections. -/
theorem half_upper (ha : IsStarProjection A) (hp : IsStarProjection P) :
    ‖A*P-P*A‖ ≤ 1/2 := by
  have he : mirror A * mirror P - mirror P * mirror A = (4:ℝ) • (A*P-P*A) := by
    rw [show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul]
    simp only [mirror,sub_mul,mul_sub,mul_add,add_mul,mul_one,one_mul]
    abel
  have h₁ := mirror_norm ha
  have h₂ := mirror_norm hp
  have hm := (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_one₀ h₁ (norm_nonneg _) h₂))
    ((norm_mul_le _ _).trans (mul_le_one₀ h₂ (norm_nonneg _) h₁)))
  rw [he,norm_smul,Real.norm_ofNat] at hm
  linarith only [hm]

#print axioms select_projection
#print axioms select_born
#print axioms half_upper
end ADM.Slice.Branch.Coherent
