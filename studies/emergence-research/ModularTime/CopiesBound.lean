import ModularTime.SplitTest

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

variable [CompleteSpace H]

theorem copies.estimate (h : copies J) {S : Set H} {ξ : K} {x y f : H}
    (a : ⟪x,y⟫_ℂ = 0) (b : ⟪y,f⟫_ℂ = 0) (M : H →L[ℂ] H)
    (t : ∀ u ∈ S, ⟪y,M u⟫_ℂ*⟪x,u⟫_ℂ = ⟪x,M u⟫_ℂ*⟪y,u⟫_ℂ)
    (s : ξ ∈ accepted J S) :
    ‖⟪y,M f⟫_ℂ‖^2 * ‖⟪x,f⟫_ℂ‖^2 ≤
      2*‖M‖^2*‖x‖^2*‖y‖^2*‖J f f-ξ‖^2 := by
  have v : ⟪splitTest J M x y,ξ⟫_ℂ = 0 := by
    apply vanishes _ s
    intro u j
    rw [h.testing,t u j,sub_self,mul_zero]
  have g := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (splitTest J M x y) (J f f-ξ)) 2
  rw [inner_sub_right,v,sub_zero,h.testing,b,mul_zero,sub_zero,
    norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow,mul_pow,mul_pow] at g
  linarith [mul_le_mul_of_nonneg_right (h.size a M) (sq_nonneg ‖J f f-ξ‖)]

def coeval (S : Set H) (M : H →L[ℂ] H) := ∀ u ∈ S, ∃ c : ℂ, M u = c • u

omit [CompleteSpace H] in
theorem coeval.cross {S : Set H} {M : H →L[ℂ] H} (t : coeval S M) (x y : H) :
    ∀ u ∈ S, ⟪y,M u⟫_ℂ*⟪x,u⟫_ℂ = ⟪x,M u⟫_ℂ*⟪y,u⟫_ℂ := by
  intro u a
  obtain ⟨c,w⟩ := t u a
  rw [w,inner_smul_right,inner_smul_right]
  ring

end ModularTime.Comparison.Noise
end
