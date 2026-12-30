import ModularTime.AtomBudget

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z : ℂ} {ξ : K} {x : H}

theorem excited_cross (a : ‖z‖ < 1) {u v : H} (p : ⟪C.g,u⟫_ℂ = 0) (q : ⟪C.g,v⟫_ℂ = 0)
    (h : H) (b : h ∈ C.passed) :
    ⟪v,C.leg z h⟫_ℂ*⟪u,h⟫_ℂ = ⟪u,C.leg z h⟫_ℂ*⟪v,h⟫_ℂ := by
  obtain ⟨c,r⟩ := C.common a h b
  rw [formula] at r
  rw [eq_sub_of_add_eq r,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
    inner_smul_right,inner_smul_right,flip p,flip q]
  ring

theorem shape (h : copies J) (b : ξ ∈ accepted J C.passed)
    (e : ‖x‖ = 1) (p : ‖⟪C.g,x⟫_ℂ‖^2 < 1)
    (a : ‖z‖ < 1) (w : ⟪x,C.leg z x⟫_ℂ = 0) :
    (1-‖⟪C.g,x⟫_ℂ‖^2)*‖C.leg z x‖^2 ≤ 2*‖J x x-ξ‖^2 := by
  have t := member.mpr a.le
  have m := (C.acts t).2.1 x
  have q : ⟪off C.g x,C.leg z x⟫_ℂ = 0 := by
    rw [off,inner_sub_left,w,inner_smul_left,m,mul_zero,sub_zero]
  have d := h.estimate q (flip w) (C.leg z) (C.excited_cross a (orth C.ground x) m) b
  have g : ‖C.leg z‖^2 ≤ 1 := norm_bound zero_le_one (fun y => by
    rw [one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (C.contract t y) _)
  rw [square_ip,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    off_mass C.ground,off_left,e,one_pow,Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr p).le] at d
  rcases (sq_nonneg ‖C.leg z x‖).eq_or_lt with f|f
  · rw [← f,mul_zero]
    positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.mpr p) f)
  have L := mul_le_mul_of_nonneg_right g
    (show 0 ≤ (1-‖⟪C.g,x⟫_ℂ‖^2)*‖C.leg z x‖^2*‖J x x-ξ‖^2 from
      mul_nonneg (mul_nonneg (sub_pos.mpr p).le f.le) (sq_nonneg _))
  linarith

end Frame

end ModularTime.Comparison.Noise
end
