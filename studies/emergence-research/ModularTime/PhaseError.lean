import ModularTime.ShapeError

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z : ℂ} {ξ : K} {x : H}

omit [CompleteSpace H] in
theorem off_reading (e : ‖x‖ = 1) :
    ⟪off x C.g,C.g⟫_ℂ = ((1-‖⟪C.g,x⟫_ℂ‖^2 : ℝ):ℂ) ∧
    ‖off x C.g‖^2 = 1-‖⟪C.g,x⟫_ℂ‖^2 := by
  have m : ‖C.g‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← square_ip,C.ground,Complex.ofReal_one]
  rw [off_left,off_mass (norm1 e),m,← inner_conj_symm x C.g,RCLike.norm_conj]
  exact ⟨rfl,rfl⟩

theorem phase_error (h : copies J) (b : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) (p : ‖⟪C.g,x⟫_ℂ‖^2 < 1)
    (a : ‖z‖ < 1) (w : ⟪x,C.leg z x⟫_ℂ = 0) :
    (1-‖⟪C.g,x⟫_ℂ‖^2)*‖C.mismatch z x‖^2 ≤ 2*(1+odds z)*‖J x x-ξ‖^2 := by
  have q := orth (norm1 e) C.g
  have d := h.estimate q (flip q) (C.augmented z) ((C.common a).cross _ _) b
  have u : ⟪off x C.g,C.leg z x⟫_ℂ = 0 := by
    rw [off,inner_sub_left,inner_smul_left,w,mul_zero,sub_zero]
    exact (C.acts (member.mpr a.le)).2.1 x
  have t := C.off_reading e
  rw [formula,inner_add_right,u,zero_add,inner_smul_right,t.1,norm_mul,norm_mul,unit_phase a,
    one_mul,Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr p).le,norm1 e,norm_one,t.2,e] at d
  have m := norm_bound (by linarith [odds_pos a] : 0 ≤ 1+odds z) (C.augmented_bound a)
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr p)
  linarith [mul_le_mul_of_nonneg_right m
    (mul_nonneg (sub_pos.mpr p).le (sq_nonneg ‖J x x-ξ‖))]

end Frame

end ModularTime.Comparison.Noise
end
