import ModularTime.ReadingStability

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

theorem copies.scale (h : copies J) (x : H) (a : ℂ) :
    J (a • x) (a • x) = a^2 • J x x := by
  have f (v w) : ⟪J (a • x) (a • x)-a^2 • J x x,J v w⟫_ℂ = 0 := by
    rw [inner_sub_left,inner_smul_left,h,h,inner_smul_left,inner_smul_left,map_pow]
    ring
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_right,inner_smul_right,f,f,mul_zero,sub_zero]

theorem copies.reflect (h : copies J) (g v : H) :
    J (g-v) (g-v) - ((2:ℂ) • J g g-J (g+v) (g+v)) = (2:ℂ) • J v v := by
  let A := J (g-v) (g-v) - ((2:ℂ) • J g g-J (g+v) (g+v)) - (2:ℂ) • J v v
  have f (x y) : ⟪A,J x y⟫_ℂ = 0 := by
    unfold copies at h
    simp only [A,inner_sub_left,inner_add_left,inner_smul_left,h,map_ofNat]
    ring
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change ⟪A,A⟫_ℂ = 0
  conv_lhs => rhs;unfold A
  simp only [inner_sub_right,inner_smul_right,f,mul_zero,sub_zero]

theorem copies.witness (h : copies J) {S : Set H} {g v : H} (a : ℂ)
    (r : g ∈ S) (t : g+v ∈ S) :
    ∃ ξ ∈ accepted J S,
      ‖J (a • (g-v)) (a • (g-v))-ξ‖^2 = 4*(‖a‖^2*‖v‖^2)^2 := by
  refine ⟨a^2 • ((2:ℂ) • J g g-J (g+v) (g+v)),?_,?_⟩
  · apply subset_closure
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,r,rfl⟩)
    exact Submodule.subset_span ⟨g+v,t,rfl⟩
  rw [h.scale,← smul_sub,h.reflect,norm_smul,norm_smul,norm_pow,
    show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow,mul_pow,h.simple]
  ring

end ModularTime.Comparison.Noise
end
