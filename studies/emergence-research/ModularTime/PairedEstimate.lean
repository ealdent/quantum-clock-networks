import ModularTime.WeightedPair

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

variable [CompleteSpace H]

theorem copies.joint (h : copies J) {S : Set H} {ξ : K} {x y f g : H} {t : ℝ}
    (e : ⟪g,g⟫_ℂ = 1) (p : t^2 ≤ 1) {A : H →L[ℂ] H}
    (u : ‖(atten g t).comp A‖ ≤ 1) (m : coeval S A) (s : ξ ∈ accepted J S)
    (a : ⟪x,y⟫_ℂ = 0) (b : ⟪y,atten g t f⟫_ℂ = 0) :
    ‖⟪y,atten g t (A f)⟫_ℂ‖^2 * ‖⟪x,atten g t f⟫_ℂ‖^2 ≤
      2*‖x‖^2*‖y‖^2*‖J f f-ξ‖^2 := by
  let M := (atten g t).comp A
  have v : ⟪pairing J M g t x y,ξ⟫_ℂ = 0 := by
    apply vanishes _ s
    intro w j
    obtain ⟨c,r⟩ := m _ j
    rw [h.paired,show M w = c • (atten g t w) by unfold M;rw [ContinuousLinearMap.comp_apply,
      r,map_smul],inner_smul_right,inner_smul_right]
    ring
  have l := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (pairing J M g t x y) (J f f-ξ)) 2
  rw [inner_sub_right,v,sub_zero,h.paired,b,mul_zero,sub_zero,
    norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow,mul_pow,mul_pow] at l
  unfold M at l
  rw [ContinuousLinearMap.comp_apply] at l
  linarith [mul_le_mul_of_nonneg_right (h.control e p a u) (sq_nonneg ‖J f f-ξ‖)]

end ModularTime.Comparison.Noise
end
