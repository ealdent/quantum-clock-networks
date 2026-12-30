import ModularTime.AreaVector

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

variable [CompleteSpace H]

theorem copies.area (h : copies J) {S : Set H} {ξ : K} {g : H} {t : ℝ}
    (e : ⟪g,g⟫_ℂ = 1) (p : t^2 ≤ 1) {A : H →L[ℂ] H}
    (u : ‖(atten g t).comp A‖ ≤ 1) (m : coeval S A) (s : ξ ∈ accepted J S) (f : H) :
    ‖atten g t (A f)‖^2*‖atten g t f‖^2-‖⟪atten g t f,atten g t (A f)⟫_ℂ‖^2 ≤
      2*‖J f f-ξ‖^2 := by
  by_cases a : atten g t f = 0
  · rw [a,norm_zero,inner_zero_left,norm_zero]
    nlinarith [sq_nonneg ‖J f f-ξ‖]
  have r := h.joint e p u m s (orth (norm1 (normalized a)) (atten g t (A f))) (off_foot a _)
  rw [off_square a,along a,normalized a,one_pow,mul_one] at r
  rw [← area_vector a]
  let d := ‖off (unitRay (atten g t f)) (atten g t (A f))‖^2
  rcases (show 0 ≤ d from sq_nonneg _).eq_or_lt with j|j
  · unfold d at j
    rw [← j,zero_mul];positivity
  exact le_of_mul_le_mul_left (by unfold d;linarith) j

end ModularTime.Comparison.Noise
end
