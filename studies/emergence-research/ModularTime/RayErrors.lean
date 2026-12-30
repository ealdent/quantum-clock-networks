import ModularTime.SquareSplit

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Squared distance of a unit vector to a ray, using any nonzero representative. -/
def missed (x f : H) := 1-‖⟪f,x⟫_ℂ‖^2/‖f‖^2

theorem missed_nonneg {x : H} (e : ‖x‖ = 1) (f : H) : 0 ≤ missed x f := by
  have b := norm_inner_le_norm (𝕜 := ℂ) f x
  rw [e,mul_one] at b
  by_cases g : f = 0
  · simp [missed,g]
  rw [missed,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) b 2

namespace Frame
variable (C : Frame H) {z : ℂ} {x : H}

theorem weight (a : ‖z‖ < 1) : ‖C.expRay z‖^2 = 1 + ‖coeff z‖^2/gap z := by
  have h : 1-conj z*z = (gap z:ℂ) := by simp [gap,Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← square_ip]
  conv_lhs => lhs;rw [expRay]
  rw [inner_add_left,inner_smul_left,active,inside _ a a,h]
  push_cast
  rw [← Complex.conj_mul']
  ring

theorem norm_ground : ‖C.g‖^2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← square_ip,C.ground,Complex.ofReal_one]

variable [CompleteSpace H]

theorem errors (a : ‖z‖ < 1) (e : ‖x‖ = 1) :
    missed x (C.expRay z) =
    ‖C.leg z x‖^2 + ‖C.mismatch z x‖^2/(1+odds z) := by
  have t := (C.acts (member.mpr a.le)).2.2 x
  rw [e,one_pow] at t
  rw [missed,C.weight a,expRay,inner_add_left,inner_smul_left,mismatch,odds]
  linarith [metric_split (gap_pos a) (coef_ne a) ⟪C.g,x⟫_ℂ ⟪C.k z,x⟫_ℂ]

end Frame

end ModularTime.Comparison.Noise
end
