import GowdyVolumeUVGaussianBase

/-! # A Gaussian volume test as an average of translated state overlaps -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest

open History (Kin shift)
open ArealFourier (fourier)
open ArealWindow (law)
open MeasureTheory
open Weyl (phase phase_norm prefactor)
open scoped InnerProductSpace ComplexConjugate

theorem weight_pos (t : ℝ) : 0 < weight t :=
  mul_pos (div_pos (sq_pos_of_pos (Weyl.prefactor_pos zero_lt_one)) (by norm_num))
    (Real.exp_pos _)

theorem integrable_weight : Integrable weight := by
  have h : 0 < (1/4:ℝ) := by norm_num
  simpa only [weight,show ∀ t : ℝ, -(1/4:ℝ)*t^2 = -t^2/4 from fun t => by ring]
    using (integrable_exp_neg_mul_sq h).const_mul (prefactor 1 ^ 2 / 2)

private theorem weight_gaussian (t : ℝ) : weight t = ‖Weyl.shape (1/4) 0 t‖^2 := by
  have hp : prefactor (1/4) ^ 2 = prefactor 1 ^ 2 / 2 := by
    apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
    rw [div_pow,← pow_mul,← pow_mul,show 2*2 = 4 by rfl,
      Weyl.prefactor_fourth (by norm_num),Weyl.prefactor_fourth zero_lt_one]
    ring
  rw [weight,Weyl.shape_norm_sq,hp,show -(1/4:ℝ)*t^2 = -t^2/4 by ring]

/-- The normalization matches the Weyl phase with no extra frequency factor. -/
theorem weight_fourier (q : ℝ) :
    (∫ t : ℝ, (weight t : ℂ) * phase (q*t)) = (Real.exp (-q^2) : ℂ) := by
  have hu : 0 < (1/4:ℝ) := by norm_num
  let f := Weyl.gaussian (1/4) 0 hu
  calc
    _ = ⟪f,Weyl.W 0 q f⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Weyl.W_ae 0 q f,Weyl.gaussian_ae (1/4) 0 hu] with t ht hf
      change f t = _ at hf
      rw [ht,Weyl.action,zero_div,sub_zero,weight_gaussian,← hf,
        ← smul_eq_mul (phase (q*t)) (f t),inner_smul_right,inner_self_eq_norm_sq_to_K,mul_comm,Complex.ofReal_pow]
      rfl
    _ = _ := by
      unfold f
      rw [Weyl.gaussian_coefficient]
      congr 2
      ring

theorem integral_weight : (∫ t : ℝ, weight t) = 1 := by
  have h := weight_fourier 0
  simpa only [zero_mul,Weyl.phase_zero,mul_one,integral_complex_ofReal,zero_pow
    (by decide : 2 ≠ 0),neg_zero,Real.exp_zero,Complex.ofReal_inj] using h

#print axioms weight_pos
#print axioms integrable_weight
#print axioms weight_fourier
#print axioms integral_weight

end ADM.Gowdy.VolumeUV.GeometryTest
