import ModularTime.RayErrors

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def separate (x y : H) := Real.sqrt (1-‖⟪y,x⟫_ℂ‖^2)
def unitRay (x : H) : H := (‖x‖:ℂ)⁻¹ • x

variable {x y g : H}

theorem normalized (h : x ≠ 0) : ‖unitRay x‖ = 1 := by
  have p := norm_pos_iff.mpr h
  rw [unitRay,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']

theorem symmetric (x y : H) : separate x y = separate y x := by
  rw [separate,separate,← inner_conj_symm y x,RCLike.norm_conj]

theorem separate_nonneg (x y : H) : 0 ≤ separate x y := Real.sqrt_nonneg _

theorem separate_sq (h : ‖x‖ = 1) (g : ‖y‖ = 1) :
    separate x y ^ 2 = 1-‖⟪y,x⟫_ℂ‖^2 := by
  have e := missed_nonneg h y
  rw [missed,g,one_pow,div_one] at e
  exact Real.sq_sqrt e

theorem unit_misses (h : ‖x‖ = 1) (g : y ≠ 0) :
    separate x (unitRay y)^2 = missed x y := by
  rw [separate_sq h (normalized g),missed,unitRay,inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow,inv_pow,← div_eq_inv_mul]

theorem off_norm (e : ‖x‖ = 1) (a : ‖g‖ = 1) : ‖off g x‖ = separate x g := by
  rw [separate,← show ‖off g x‖^2 = 1-‖⟪g,x⟫_ℂ‖^2 by rw [off_mass (norm1 a),e,one_pow]]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem scalar_split (e : ‖g‖ = 1) (x y : H) :
    ⟪x,y⟫_ℂ = ⟪x,g⟫_ℂ * ⟪g,y⟫_ℂ + ⟪off g x,off g y⟫_ℂ := by
  have h := orth (norm1 e) y
  conv_rhs => rhs;lhs;rw [off]
  rw [inner_sub_left,inner_smul_left,h,mul_zero,sub_zero,off,inner_sub_right,inner_smul_right]
  ring

end ModularTime.Comparison.Noise
end
