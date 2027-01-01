import GowdyVolumeUVGaussianBase

/-! # Gaussian loss as a shift overlap deficit

On a fixed Gaussian modulus the loss is pointwise nonnegative. Its
integral is the real part of the deficit in the translation coefficient.
The pointwise envelope comes from completing the square at the midpoint. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open History (shift shift_ae)
open MeasureTheory
open Weyl (vacuum prefactor)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

private theorem loss_ae (x : Weyl.H) (t : ℝ) :
    (fun k => loss x k (k-t)) =ᵐ[volume] fun k =>
      (⟪vacuum k,shift t vacuum k⟫_ℂ).re - (⟪x k,shift t x k⟫_ℂ).re := by
  filter_upwards [shift_ae t vacuum, shift_ae t x, shape_ae,
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae shape_ae]
    with k hv hx h₀ h₁
  rw [hv, hx, h₀, h₁, RCLike.inner_apply', RCLike.inner_apply']
  change _ = (conj (shape k:ℂ) * (shape (k-t):ℂ)).re - (conj (x k) * x (k-t)).re
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem loss_integrable (x : Weyl.H) (t : ℝ) :
    Integrable (fun k : ℝ => loss x k (k-t)) :=
  ((L2.integrable_inner (𝕜 := ℂ) vacuum (shift t vacuum)).re.sub
    (L2.integrable_inner (𝕜 := ℂ) x (shift t x)).re).congr (loss_ae x t).symm

theorem loss_integral (x : Weyl.H) (t : ℝ) :
    (∫ k : ℝ, loss x k (k-t)) =
      (⟪vacuum,shift t vacuum⟫_ℂ).re - (⟪x,shift t x⟫_ℂ).re := by
  have h₀ := L2.integrable_inner (𝕜 := ℂ) vacuum (shift t vacuum)
  have h₁ := L2.integrable_inner (𝕜 := ℂ) x (shift t x)
  rw [integral_congr_ae (loss_ae x t), L2.inner_def, L2.inner_def]
  exact (integral_sub h₀.re h₁.re).trans (congrArg₂ (· - ·) (integral_re h₀) (integral_re h₁))

theorem loss_nonneg {x : Weyl.H} (hx : ∀ᵐ k : ℝ, ‖x k‖ = ‖vacuum k‖) (t : ℝ) :
    ∀ᵐ k : ℝ, 0 ≤ loss x k (k-t) := by
  have hh : ∀ᵐ k : ℝ, ‖x k‖ = shape k := by
    filter_upwards [hx, shape_ae] with k h₀ h₁
    rw [h₀, h₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (shape_pos k)]
  filter_upwards [hh, (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hh]
    with k h₀ h₁
  rw [loss, sub_nonneg]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, h₀, h₁]

theorem shape_le (k t : ℝ) : shape k * shape (k-t) ≤ 2 * weight t := by
  rw [shape, shape, weight, mul_mul_mul_comm, ← Real.exp_add, ← sq,
    ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (2*k-t)]

#print axioms loss_integrable
#print axioms loss_integral
#print axioms loss_nonneg
#print axioms shape_le

end ADM.Gowdy.VolumeUV.GeometryTest
