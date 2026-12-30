import TorusSharpBase

/-! # The smeared position observable in one configuration coordinate -/

noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory
open scoped Real ComplexConjugate

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {f : ℝ → ℝ} {C : ℝ}

/-- Each kernel is a translated Gaussian of unit mass. -/
theorem kernel_integral (t : ℝ) : (∫ x, kernel x t) = 1 := by
  unfold kernel
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-2 * x ^ 2)) (t / 2),
    integral_gaussian, ← Real.sqrt_mul (by positivity),
    show (2 : ℝ) / π * (π / 2) = 1 by field_simp, Real.sqrt_one]

private theorem kernel_nonneg (x t : ℝ) : 0 ≤ kernel x t := by
  unfold kernel
  positivity

private theorem kernel_integrable (t : ℝ) : Integrable (fun x => kernel x t) := by
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).comp_sub_right
    (t / 2)).const_mul _

theorem smear_le (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (t : ℝ) : |smear f t| ≤ C := by
  have hmaj := (kernel_integrable t).mul_const C
  have hle (x : ℝ) : |kernel x t * f x| ≤ kernel x t * C := by
    rw [abs_mul, abs_of_nonneg (kernel_nonneg x t)]
    exact mul_le_mul_of_nonneg_left (hC x) (kernel_nonneg x t)
  have hint : Integrable (fun x => kernel x t * f x) :=
    hmaj.mono' (by unfold kernel; fun_prop) (Filter.Eventually.of_forall hle)
  calc
    |smear f t| ≤ ∫ x, |kernel x t * f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, kernel x t * C := integral_mono hint.abs hmaj hle
    _ = C := by rw [integral_mul_const, kernel_integral, one_mul]

theorem smear_one : smear (fun _ => 1) = fun _ => 1 := by
  funext t
  simp [smear, kernel_integral]

/-- The product of the two wave functions has a quadratic exponent in the position. -/
private theorem ket_pair (z w : ℂ) (t : ℝ) :
    conj (ket z t) * ket w t =
      (Real.sqrt (2 * π) : ℂ)⁻¹ * Real.exp (-(‖z‖^2)/2) * Real.exp (-(‖w‖^2)/2) *
      Complex.exp (-(1/2 : ℂ) * t^2 + (w + conj z) * t + (-(w^2 + (conj z)^2)/2)) := by
  have hsq : (gauss t : ℂ)^2 =
      (Real.sqrt (2 * π) : ℂ)⁻¹ * Complex.exp (-(t : ℂ)^2 / 2) := by
    rw [← Complex.ofReal_pow, gauss, mul_pow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      sq (Real.exp _), ← Real.exp_add, show -(t^2)/4 + -(t^2)/4 = -(t^2)/2 by ring,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    push_cast
    rfl
  calc
    _ = (gauss t : ℂ)^2 * Real.exp (-(‖z‖^2)/2) * Real.exp (-(‖w‖^2)/2) *
        Complex.exp (conj z * t - (conj z)^2/2) * Complex.exp (w * t - w^2/2) := by
      simp only [ket, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_div₀,
        map_pow, map_ofNat]
      ring
    _ = _ := by
      rw [hsq, show -(1/2 : ℂ) * t^2 + (w + conj z) * t + (-(w^2 + (conj z)^2)/2) =
        -(t : ℂ)^2 / 2 + (conj z * t - (conj z)^2/2) + (w * t - w^2/2) by ring,
        Complex.exp_add, Complex.exp_add]
      ring

private theorem ket_pair_integrable (z w : ℂ) :
    Integrable (fun t => conj (ket z t) * ket w t) := by
  simp_rw [ket_pair]
  exact (integrable_cexp_quadratic' (b := -(1/2)) (by norm_num) _ _).const_mul _

/-- Integrating the absolute kernel in the second variable leaves the norm of the pair. -/
private theorem joint_integrable (z w : ℂ) :
    Integrable (fun p : ℝ × ℝ => conj (ket z p.1) * ket w p.1 * (kernel p.2 p.1 : ℂ))
      (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      conj (ket z p.1) * ket w p.1 * (kernel p.2 p.1 : ℂ)) := by
    unfold ket gauss kernel
    fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
  · exact ((kernel_integrable t).ofReal (𝕜 := ℂ)).const_mul (conj (ket z t) * ket w t)
  · refine (ket_pair_integrable z w).norm.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kernel_nonneg _ t), integral_const_mul, kernel_integral, mul_one]

private theorem density_normalization :
    (Real.sqrt (2 * π) : ℂ)⁻¹ * (Real.sqrt (2 / π) : ℂ) *
      ((π : ℂ) / -(-1 : ℂ)) ^ (1/2 : ℂ) = (Real.sqrt π : ℂ)⁻¹ := by
  have hp : (π : ℂ) ^ (1/2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [neg_neg, div_one, hp, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  congr 1
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
  have hπ : 0 < Real.sqrt π := by positivity
  have h₂ : 0 < Real.sqrt 2 := by positivity
  field_simp

/-- The kernel contributes the second half of the quadratic term in the position. -/
private theorem kernel_pair_integral (z w : ℂ) (x : ℝ) :
    (∫ t : ℝ, conj (ket z t) * ket w t * (kernel x t : ℂ)) =
      (Real.sqrt π : ℂ)⁻¹ * Real.exp (-(‖z‖^2)/2) * Real.exp (-(‖w‖^2)/2) *
        Complex.exp (-((w - conj z)^2)/4) * Complex.exp (-(x : ℂ)^2 + (w + conj z) * x) := by
  let c : ℂ := 2 * x + w + conj z
  let d : ℂ := -2 * (x : ℂ)^2 - (w^2 + (conj z)^2)/2
  have h (t : ℝ) : conj (ket z t) * ket w t * (kernel x t : ℂ) =
      ((Real.sqrt (2 * π) : ℂ)⁻¹ * (Real.sqrt (2 / π) : ℂ) *
        Real.exp (-(‖z‖^2)/2) * Real.exp (-(‖w‖^2)/2)) *
      Complex.exp ((-1 : ℂ) * t^2 + c * t + d) := by
    have he : (-1 : ℂ) * t^2 + c * t + d =
        (-(1/2 : ℂ) * t^2 + (w + conj z) * t + (-(w^2 + (conj z)^2)/2)) +
          ((-2 * (x - t / 2)^2 : ℝ) : ℂ) := by
      dsimp [c, d]
      push_cast
      ring
    rw [ket_pair, kernel, Complex.ofReal_mul, Complex.ofReal_exp (-2 * (x - t/2)^2),
      he, Complex.exp_add _ ((-2 * (x - t/2)^2 : ℝ) : ℂ)]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0)]
  have he : d - c^2 / (4 * (-1)) =
      -((w - conj z)^2)/4 + (-(x : ℂ)^2 + (w + conj z) * x) := by
    dsimp [d, c]
    ring
  rw [he, Complex.exp_add, ← density_normalization]
  ring

/-- Configuration-space matrix elements agree with the reduced Bargmann integral. -/
theorem position (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (z w : ℂ) :
    (∫ t : ℝ, conj (ket z t) * (smear f t : ℂ) * ket w t) = reduced f z w := by
  have hj : Integrable (Function.uncurry fun t x : ℝ =>
      (f x : ℂ) * (conj (ket z t) * ket w t * (kernel x t : ℂ))) (volume.prod volume) := by
    refine (joint_integrable z w).bdd_mul' (f := fun p : ℝ × ℝ => (f p.2 : ℂ))
      (c := C) (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC p.2
  calc
    _ = ∫ t : ℝ, ∫ x : ℝ, (f x : ℂ) * (conj (ket z t) * ket w t * (kernel x t : ℂ)) := by
      congr 1
      funext t
      rw [smear, ← integral_complex_ofReal, ← integral_const_mul, ← integral_mul_const]
      congr 1
      funext x
      rw [Complex.ofReal_mul]
      ring
    _ = ∫ x : ℝ, ∫ t : ℝ, (f x : ℂ) * (conj (ket z t) * ket w t * (kernel x t : ℂ)) :=
      integral_integral_swap hj
    _ = reduced f z w := by
      rw [reduced, ← integral_const_mul]
      congr 1
      funext x
      rw [integral_const_mul, kernel_pair_integral]
      ring

#print axioms kernel_integral
#print axioms smear_le
#print axioms smear_one
#print axioms position

end ADM.Quantum.Sharp
