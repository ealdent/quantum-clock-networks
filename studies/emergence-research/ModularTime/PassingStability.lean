import ModularTime.WeightedShape

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z : ℂ} {ξ : K} {x : H}

/-- Joint estimate for the shape of the reading and the atom-relative phase and scale. -/
theorem stable_exp (h : copies J) (b : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) (p : ‖⟪C.g,x⟫_ℂ‖^2 < 1) :
    ∃ z, ‖z‖ < 1 ∧ (1-‖⟪C.g,x⟫_ℂ‖^2)*missed x (C.expRay z) ≤ 2*‖J x x-ξ‖^2 := by
  obtain ⟨z,a,w⟩ := C.center (by rwa [e,one_pow])
  refine ⟨z,a,?_⟩
  have r := h.area C.ground (factor_small a) (C.norm_small a) (C.common a) b x
  rw [← C.aligned_loss a w e,prob] at r
  exact le_trans (le_add_of_nonneg_right (by positivity)) r

/-- With no overlap promise, a fourth-root guarantee on projective distance. -/
theorem stable_all (h : copies J) (b : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) : ∃ v ∈ C.passed, (missed x v)^2 ≤ 2*‖J x x-ξ‖^2 := by
  rcases le_or_gt ((1-‖⟪C.g,x⟫_ℂ‖^2)^2) (2*‖J x x-ξ‖^2) with g|g
  · exact ⟨C.g,Or.inl rfl,by rwa [missed,C.norm_ground,div_one]⟩
  have v := missed_nonneg e C.g
  rw [missed,C.norm_ground,div_one] at v
  have p : ‖⟪C.g,x⟫_ℂ‖^2 < 1 := by
    rcases v.eq_or_lt with j|j
    · rw [← j] at g
      nlinarith [sq_nonneg ‖J x x-ξ‖]
    exact sub_pos.mp j
  obtain ⟨z,a,u⟩ := C.stable_exp h b e p
  refine ⟨C.expRay z,Or.inr ⟨z,a,rfl⟩,?_⟩
  have w := u.trans_lt g
  rw [sq (1-‖⟪C.g,x⟫_ℂ‖^2)] at w
  have j := lt_of_mul_lt_mul_left w v
  rw [sq (missed x (C.expRay z))]
  exact (mul_le_mul_of_nonneg_right j.le (missed_nonneg e _)).trans u

end Frame

end ModularTime.Comparison.Noise
end
