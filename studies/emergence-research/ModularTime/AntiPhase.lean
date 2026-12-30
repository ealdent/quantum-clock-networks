import ModularTime.ExcitedPart

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable (C : Frame H) {a b : ℝ}

theorem negative_bound {u v : H} (t : 0 ≤ (⟪u,v⟫_ℂ).re) (m : ‖v‖^2 ≤ 1) :
    ‖1-⟪u,v⟫_ℂ‖^2 ≤ 1+‖u‖^2 := by
  have w := (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2)
  rw [mul_pow] at w
  have j := w.trans (mul_le_of_le_one_right (sq_nonneg _) m)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at j ⊢
  rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  linarith

theorem closest {z : ℂ} (h : ‖z‖ < 1) (m : ‖C.tailVec z‖^2 ≤ 1) (r : ℂ)
    (y : H) (g : y ∈ C.passed) :
    1-‖r‖^2 ≤ missed (r • (C.g-C.tailVec z)) y := by
  rw [missed,sub_le_sub_iff_left,inner_smul_right,norm_mul,mul_pow]
  rcases g with rfl | ⟨w,b,rfl⟩
  · rw [inner_sub_right,C.ground,C.tail_ortho,sub_zero,norm_one,C.norm_ground,one_pow,
      mul_one,div_one]
  have v := C.tail_cross b h
  change ‖r‖^2 * ‖⟪C.g+C.tailVec w,C.g-C.tailVec z⟫_ℂ‖^2/‖C.g+C.tailVec w‖^2 ≤ _
  rw [C.plus_tail,div_le_iff₀ (by positivity),inner_add_left,inner_sub_right,inner_sub_right,
    C.ground,C.tail_ortho,flip (C.tail_ortho w),sub_zero,zero_sub,← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (negative_bound v.le m) (sq_nonneg _)

end Frame

end ModularTime.Comparison.Noise
end
