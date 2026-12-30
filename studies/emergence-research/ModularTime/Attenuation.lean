import ModularTime.RayTriangle

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Attenuation of one unit direction. -/
def atten (g : H) (t : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H + (((t:ℂ)-1) • innerSL ℂ g).smulRight g

variable {g x y : H} {t : ℝ}

theorem atten_eq (g x : H) (t : ℝ) :
    atten g t x = x+(((t:ℂ)-1)*⟪g,x⟫_ℂ) • g := rfl

theorem atten_symm (g x y : H) (t : ℝ) :
    ⟪atten g t x,y⟫_ℂ = ⟪x,atten g t y⟫_ℂ := by
  rw [atten_eq,atten_eq,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,map_mul,map_sub,Complex.conj_ofReal,map_one,inner_conj_symm]
  ring

theorem atten_pair (e : ⟪g,g⟫_ℂ = 1) (x y : H) (t : ℝ) :
    ⟪atten g t x,atten g t y⟫_ℂ =
    ⟪x,y⟫_ℂ - (1-(t:ℂ)^2)*conj ⟪g,x⟫_ℂ*⟪g,y⟫_ℂ := by
  rw [atten_symm,atten_eq,atten_eq,inner_add_right,inner_smul_right,inner_add_right,
    inner_smul_right,inner_add_right,inner_smul_right,e,inner_conj_symm]
  ring

theorem atten_sq (e : ⟪g,g⟫_ℂ = 1) (x : H) (t : ℝ) :
    ‖atten g t x‖^2 = ‖x‖^2 - (1-t^2)*‖⟪g,x⟫_ℂ‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← square_ip,← square_ip,atten_pair e,mul_assoc,Complex.conj_mul']

end ModularTime.Comparison.Noise
end
