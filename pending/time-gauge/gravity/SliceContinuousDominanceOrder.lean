import SliceContinuousDominanceCayley

/-! # A weighted quadratic test implies an ordinary operator bound -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

theorem reflect_form (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (hy : IsSelfAdjoint Y)
    (hp : ∀ x, 0 ≤ (⟪A x,Y x⟫_ℂ).re) : Pos Y := by
  apply reflect h₀ h₁ ha hs
  constructor
  · rw [IsSelfAdjoint,star_add,star_mul,star_mul,ha.star_eq,hy.star_eq,add_comm]
  intro x
  have e₁ : ⟪A x,Y x⟫_ℂ = ⟪x,(A*Y) x⟫_ℂ := ha.isSymmetric _ _
  have e₂ : ⟪Y x,A x⟫_ℂ = ⟪x,(Y*A) x⟫_ℂ := hy.isSymmetric _ _
  have e₃ : (⟪Y x,A x⟫_ℂ).re = (⟪A x,Y x⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,← e₁,← e₂,e₃]
  exact add_nonneg (hp x) (hp x)

theorem square_inner (ha : IsSelfAdjoint A) (x : E) :
    (⟪(A^2) x,x⟫_ℂ).re = ‖A x‖^2 := by
  have he : ⟪(A*A) x,x⟫_ℂ = ⟪A x,A x⟫_ℂ := ha.isSymmetric (A x) x
  rw [pow_two,he]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

/-- The noncommuting weight A² can be removed without a loss of constants.
A lower spectral bound is essential. -/
theorem cancel (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (hy : Pos Y) (hb : 0 ≤ b)
    (h : ∀ x, (⟪(A^2) x,Y x⟫_ℂ).re ≤ b * ‖A x‖^2) : ‖Y‖ ≤ b := by
  let Z := (b:ℂ) • (1 : Op E) - Y
  have hz : IsSelfAdjoint Z := by
    rw [IsSelfAdjoint]
    simp only [Z,star_sub,star_smul,Complex.star_def,Complex.conj_ofReal,star_one,hy.self.star_eq]
  have hp : Pos Z := by
    apply reflect_form (sq_pos_of_pos h₀) (pow_le_one₀ h₀.le h₁)
      (ha.pow 2) (square_spec h₀ ha hs) hz
    intro x
    simp only [Z,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
      Complex.re_ofReal_mul,square_inner ha]
    exact sub_nonneg.mpr (h x)
  apply hy.norm_le hb
  intro x
  have hh := hp.nonneg x
  have he : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp only [Z,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
    Complex.re_ofReal_mul,he] at hh
  exact sub_nonneg.mp hh

#print axioms reflect_form
#print axioms square_inner
#print axioms cancel
end ADM.Slice.Dominance
