import ModularTime.ContractionPair

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

open ContinuousLinearMap
variable [CompleteSpace H]

def pairing (J : H → H → K) (M : H →L[ℂ] H) (g : H) (t : ℝ) (x y : H) :=
  (J (adjoint M y) (atten g t x)-J (adjoint M x) (atten g t y))+
  (J (atten g t x) (adjoint M y)-J (atten g t y) (adjoint M x))

theorem copies.control (h : copies J) {g x y : H} {t : ℝ}
    (e : ⟪g,g⟫_ℂ = 1) (p : t^2 ≤ 1)
    (a : ⟪x,y⟫_ℂ = 0) {M : H →L[ℂ] H} (u : ‖M‖ ≤ 1) :
    ‖pairing J M g t x y‖^2 ≤ 8*‖x‖^2*‖y‖^2 := by
  unfold pairing
  have w : ‖adjoint M‖ ≤ 1 := by rwa [adjoint.norm_map]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  linarith [h.contract_pair e p a w,h.swap.contract_pair e p a w,
    sq_nonneg (‖J (adjoint M y) (atten g t x)-J (adjoint M x) (atten g t y)‖-
    ‖J (atten g t x) (adjoint M y)-J (atten g t y) (adjoint M x)‖)]

theorem copies.paired (h : copies J) (M : H →L[ℂ] H) (g : H) (t : ℝ) (x y f : H) :
    ⟪pairing J M g t x y,J f f⟫_ℂ =
      2*(⟪y,M f⟫_ℂ*⟪x,atten g t f⟫_ℂ-⟪x,M f⟫_ℂ*⟪y,atten g t f⟫_ℂ) := by
  unfold copies at h
  simp only [pairing,inner_add_left,inner_sub_left,h,adjoint_inner_left,atten_symm]
  ring

end ModularTime.Comparison.Noise
end
