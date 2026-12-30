import ModularTime.StrongBalance

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def off (g x : H) := x-⟪g,x⟫_ℂ • g

variable {g x : H}

theorem norm1 (a : ‖g‖ = 1) : ⟪g,g⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,a]
  norm_num

theorem orth (a : ⟪g,g⟫_ℂ = 1) (x : H) : ⟪g,off g x⟫_ℂ = 0 := by
  rw [off,inner_sub_right,inner_smul_right,a,mul_one,sub_self]

theorem flip {u v : H} (a : ⟪u,v⟫_ℂ = 0) : ⟪v,u⟫_ℂ = 0 := by
  rw [← inner_conj_symm,a,map_zero]

theorem square_ip (x : H) : ⟪x,x⟫_ℂ = (‖x‖:ℂ)^2 :=
  inner_self_eq_norm_sq_to_K _

theorem off_left (g x : H) :
    ⟪off g x,x⟫_ℂ = ((‖x‖^2-‖⟪g,x⟫_ℂ‖^2:ℝ):ℂ) := by
  rw [off,inner_sub_left,inner_smul_left,Complex.conj_mul',inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem off_mass (a : ⟪g,g⟫_ℂ = 1) (x : H) :
    ‖off g x‖^2 = ‖x‖^2-‖⟪g,x⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  rw [← off_left g,Complex.ofReal_pow]
  rw [← square_ip]
  conv_lhs => rhs; rw [off]
  rw [inner_sub_right,inner_smul_right,flip (orth a x),mul_zero,sub_zero]

namespace Frame
variable [CompleteSpace H] (C : Frame H)

theorem center (p : ‖⟪C.g,x⟫_ℂ‖^2 < ‖x‖^2) :
    ∃ z, ‖z‖ < 1 ∧ ⟪x,C.leg z x⟫_ℂ = 0 := by
  let s := ‖x‖^2-‖⟪C.g,x⟫_ℂ‖^2
  have j : 0 < s := sub_pos.mpr p
  apply disc_zero (f := fun z => ⟪x,C.leg z x⟫_ℂ)
    (continuousOn_const.inner (C.strong x)) (show -(s:ℂ) ≠ 0 by simp [j.ne'])
  intro z a
  rw [C.boundary a]
  change ⟪x,-z • off C.g x⟫_ℂ = _
  rw [inner_smul_right,← inner_conj_symm x (off C.g x),off_left,Complex.conj_ofReal]
  unfold s
  ring

end Frame

end ModularTime.Comparison.Noise
end
