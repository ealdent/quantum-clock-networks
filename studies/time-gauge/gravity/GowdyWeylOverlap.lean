import GowdyWeylGaussian

/-! # The vacuum component of a squeezed Gaussian

Squaring the complex Gaussian integral avoids a branch choice for the
square root. The final positive phase convention is imposed separately.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private def pole (u s : ℝ) : ℂ := ⟨(1+u)/2,-s/2⟩

private theorem pole_eq (u s : ℝ) :
    pole u s = (1+(u:ℂ)-(s:ℂ)*Complex.I)/2 := by
  apply Complex.ext <;> simp [pole]

private theorem pole_pos (u s : ℝ) (hu : 0 < u) : 0 < (pole u s).re := by
  change 0 < (1+u)/2
  positivity

private theorem overlap_integral (u s : ℝ) (hu : 0 < u) :
    ⟪vacuum,gaussian u s hu⟫_ℂ =
    (prefactor 1:ℂ) * prefactor u * ∫ x : ℝ, Complex.exp (-pole u s * (x:ℂ)^2) := by
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gaussian_ae 1 0 zero_lt_one,gaussian_ae u s hu] with x hx hy
  simp only [vacuum,hx,hy,RCLike.inner_apply',shape,map_mul,← Complex.exp_conj,
    map_add,Complex.conj_ofReal,Complex.conj_I]
  rw [mul_mul_mul_comm,← Complex.exp_add,pole_eq]
  congr 2
  push_cast
  ring

theorem overlap_fourth (u s : ℝ) (hu : 0 < u) :
    (‖⟪vacuum,gaussian u s hu⟫_ℂ‖ ^ 2)^2 = u / (((1+u)^2 + s^2)/4) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hn : ‖pole u s‖^2 = ((1+u)^2+s^2)/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [pole]
    ring
  rw [overlap_integral,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (prefactor_pos zero_lt_one),
    abs_of_pos (prefactor_pos hu),mul_pow,mul_pow,← norm_pow,
    integral_gaussian_sq_complex (pole_pos u s hu),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,mul_pow,mul_pow,div_pow,← pow_mul,← pow_mul,
    show 2*2 = (4:ℕ) by rfl,prefactor_fourth hu,prefactor_fourth zero_lt_one,hn]
  have hd : 0 < ((1+u)^2+s^2)/4 := by positivity
  field_simp

#print axioms overlap_fourth
end ADM.Gowdy.Weyl
