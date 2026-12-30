import ModularTime.Attenuation

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

theorem copies.rank_correction (h : copies J) {g : H} (e : ⟪g,g⟫_ℂ = 1)
    (u v x y : H) (t : ℝ) :
    ‖J u (atten g t x)-J v (atten g t y)‖^2 =
      ‖J u x-J v y‖^2 - (1-t^2)*‖⟪g,x⟫_ℂ • u-⟪g,y⟫_ℂ • v‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← square_ip,← square_ip,← square_ip]
  unfold copies at h
  simp only [inner_sub_left,inner_sub_right,h,atten_pair e,inner_smul_left,inner_smul_right]
  ring

theorem copies.contract_pair (h : copies J) {g x y : H} {t : ℝ}
    (e : ⟪g,g⟫_ℂ = 1) (p : t^2 ≤ 1)
    (a : ⟪x,y⟫_ℂ = 0) {M : H →L[ℂ] H} (u : ‖M‖ ≤ 1) :
    ‖J (M y) (atten g t x)-J (M x) (atten g t y)‖^2 ≤ 2*‖x‖^2*‖y‖^2 := by
  rw [h.rank_correction e]
  have v := pow_le_pow_left₀ (norm_nonneg _) u 2
  linarith [h.norm_pair a M,mul_le_mul_of_nonneg_right v
    (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)),
    mul_nonneg (sub_nonneg.mpr p)
      (sq_nonneg ‖⟪g,x⟫_ℂ • M y-⟪g,y⟫_ℂ • M x‖)]

end ModularTime.Comparison.Noise
end
