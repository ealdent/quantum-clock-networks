import GowdyVolumeUVGaussianBase

/-! # Gaussian vacuum fidelity as an integrated two-point loss -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open MeasureTheory
open Weyl (vacuum)
open scoped InnerProductSpace ComplexConjugate

private abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

private def pair (x : Weyl.H) (z : ℝ × ℝ) : ℝ :=
  RCLike.re (⟪x z.1, vacuum z.1⟫_ℂ * ⟪vacuum z.2, x z.2⟫_ℂ)

private theorem pair_integrable (x : Weyl.H) : Integrable (pair x) plane :=
  ((L2.integrable_inner (𝕜 := ℂ) x vacuum).mul_prod
    (L2.integrable_inner (𝕜 := ℂ) vacuum x)).re

private theorem pair_integral (x : Weyl.H) :
    (∫ z, pair x z ∂plane) = ‖⟪vacuum, x⟫_ℂ‖ ^ 2 := by
  have hi := (L2.integrable_inner (𝕜 := ℂ) x vacuum).mul_prod
    (L2.integrable_inner (𝕜 := ℂ) vacuum x)
  rw [show (∫ z, pair x z ∂plane) = _ from integral_re hi, plane,
    integral_prod_mul (fun k : ℝ => ⟪x k, vacuum k⟫_ℂ)
      (fun l : ℝ => ⟪vacuum l, x l⟫_ℂ),
    ← L2.inner_def, ← L2.inner_def, ← inner_conj_symm x vacuum,
    ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private def kernel (x : Weyl.H) (z : ℝ × ℝ) :=
  shape z.1 * shape z.2 * loss x z.1 z.2

private theorem kernel_ae (x : Weyl.H) :
    kernel x =ᵐ[plane] pair vacuum - pair x := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae shape_ae,
    Measure.quasiMeasurePreserving_snd.ae shape_ae] with z hk hl
  simp only [kernel, loss, Pi.sub_apply, pair, RCLike.inner_apply', hk, hl,
    Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem kernel_integrable (x : Weyl.H) : Integrable (kernel x) plane :=
  ((pair_integrable vacuum).sub (pair_integrable x)).congr (kernel_ae x).symm

private theorem kernel_integral (x : Weyl.H) :
    (∫ z, kernel x z ∂plane) = 1 - ‖⟪vacuum, x⟫_ℂ‖ ^ 2 := by
  rw [integral_congr_ae (kernel_ae x),
    integral_sub' (pair_integrable vacuum) (pair_integrable x), pair_integral, pair_integral,
    inner_self_eq_norm_sq_to_K, Weyl.vacuum_norm]
  norm_num

private theorem shear :
    MeasurePreserving (fun z : ℝ × ℝ => (z.2, z.2 - z.1)) plane plane := by
  simpa only [Function.comp_def, add_sub_cancel] using
    (measurePreserving_add_prod (volume : Measure ℝ) volume).comp
      (measurePreserving_prod_sub volume volume)

private theorem shifted_integrable (x : Weyl.H) :
    Integrable (fun z : ℝ × ℝ =>
      shape z.2 * shape (z.2 - z.1) * loss x z.2 (z.2 - z.1)) plane :=
  (shear.integrable_comp (kernel_integrable x).aestronglyMeasurable).mpr
    (kernel_integrable x)

theorem fiber_integrable (x : Weyl.H) :
    ∀ᵐ t : ℝ, Integrable (fun k : ℝ => shape k * shape (k-t) * loss x k (k-t)) :=
  (shifted_integrable x).prod_right_ae

theorem integrable_fidelity (x : Weyl.H) :
    Integrable (fun t : ℝ => ∫ k : ℝ, shape k * shape (k-t) * loss x k (k-t)) :=
  (shifted_integrable x).integral_prod_left

theorem fidelity (x : Weyl.H) :
    1 - ‖⟪vacuum, x⟫_ℂ‖ ^ 2 =
      ∫ t : ℝ, ∫ k : ℝ, shape k * shape (k-t) * loss x k (k-t) := by
  have hm := integral_map shear.measurable.aemeasurable
    (f := kernel x) (by rw [shear.map_eq]; exact (kernel_integrable x).aestronglyMeasurable)
  rw [shear.map_eq, kernel_integral] at hm
  exact hm.trans (integral_prod _ (shifted_integrable x))

#print axioms fiber_integrable
#print axioms integrable_fidelity
#print axioms fidelity

end ADM.Gowdy.VolumeUV.GeometryTest
