import Frontiers.path_capacity.extensions.SphereArc

/-! Equality in the spherical triangle bound fixes the intermediate
point unless the endpoints are antipodal. The sine identity works in
the antipodal case too, but its coefficient then vanishes. -/
namespace PathSphere
open Real
open scoped RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem polar_sine (a b : ℝ) :
    sin b ^ 2 + sin a ^ 2 + 2 * sin b * sin a * cos (a+b) = sin (a+b)^2 := by
  rw [cos_add,sin_add]
  linear_combination -(sin a)^2 * (sin_sq_add_cos_sq b) - (sin b)^2 * (sin_sq_add_cos_sq a)

theorem between {x y z : V} {a b : ℝ} (u : ‖x‖ = 1) (v : ‖y‖ = 1) (w : ‖z‖ = 1)
    (p : ⟪x,y⟫ = cos a) (q : ⟪z,y⟫ = cos b) (r : ⟪x,z⟫ = cos (a+b)) :
    sin (a+b) • y = sin b • x + sin a • z := by
  let t := sin b • x + sin a • z
  have m : ⟪t,y⟫ = sin (a+b) := by
    unfold t
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,p,q,sin_add]
    ring
  have n : ‖t‖^2 = sin (a+b)^2 := by
    unfold t
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,u,w,
      mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,r,
      ← polar_sine]
    ring
  symm
  change t = _
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,n,
    real_inner_smul_right,m,norm_smul,v,mul_one,Real.norm_eq_abs,sq_abs]
  ring

end
end PathSphere
