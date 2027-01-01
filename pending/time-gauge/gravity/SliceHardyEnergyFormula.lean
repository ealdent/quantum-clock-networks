import SliceHardyEnergyModulation
import SliceHardyBase

/-! # Translation energy on its full strong domain -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {x w : Shift.H}

/-- In the Fourier convention of the project, the strong velocity is −ir x̂. -/
theorem fourier_velocity (hd : HasDerivAt (fun s => Shift.U s x) w 0) :
    ∀ᵐ r : ℝ ∂volume, fourier w r = -Complex.I * r * fourier x r := by
  have he : HasDerivAt (fun s => fourier (Shift.U s x)) (fourier w) 0 :=
    (fourier.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 hd
  simp only [fourier_U] at he
  exact modulation_ae he

/-- The expectation formula also holds outside the positive sector, with signed weight. -/
theorem energy_formula (hd : HasDerivAt (fun s => Shift.U s x) w 0) :
    Integrable (fun r : ℝ => r * ‖fourier x r‖^2) volume ∧
    -(⟪x,w⟫_ℂ).im = ∫ r : ℝ, r * ‖fourier x r‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (fourier x) (fourier w)
  have he : (fun r : ℝ => -(⟪fourier x r, fourier w r⟫_ℂ).im) =ᵐ[volume]
      fun r : ℝ => r * ‖fourier x r‖^2 := by
    filter_upwards [fourier_velocity hd] with r hr
    rw [hr,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.neg_im,Complex.neg_re,Complex.I_im,Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,
      ← Complex.ofReal_pow]
    ring
  refine ⟨hi.im.neg.congr he, ?_⟩
  rw [← fourier.inner_map_map x w,L2.inner_def]
  calc
    _ = ∫ r : ℝ, -(⟪fourier x r, fourier w r⟫_ℂ).im := by
      rw [integral_neg]
      exact congrArg Neg.neg (integral_im hi).symm
    _ = _ := integral_congr_ae he

theorem energy_density_nonneg
    (hp : ∀ᵐ r : ℝ ∂volume, r < 0 → fourier x r = 0) :
    (0 : ℝ → ℝ) ≤ᵐ[volume] fun r : ℝ => r * ‖fourier x r‖^2 := by
  filter_upwards [hp] with r hr
  by_cases h : r < 0
  · simp [hr h]
  exact mul_nonneg (le_of_not_gt h) (sq_nonneg _)

theorem energy_nonneg
    (hp : ∀ᵐ r : ℝ ∂volume, r < 0 → fourier x r = 0)
    (hd : HasDerivAt (fun s => Shift.U s x) w 0) : 0 ≤ -(⟪x,w⟫_ℂ).im := by
  rw [(energy_formula hd).2]
  exact integral_nonneg_of_ae (energy_density_nonneg hp)

/-- The single zero-frequency point is null, so zero energy forces the zero vector. -/
theorem energy_pos
    (hp : ∀ᵐ r : ℝ ∂volume, r < 0 → fourier x r = 0)
    (hd : HasDerivAt (fun s => Shift.U s x) w 0) (hx : x ≠ 0) :
    0 < -(⟪x,w⟫_ℂ).im := by
  refine (energy_nonneg hp hd).lt_of_ne fun hz => hx ?_
  rw [(energy_formula hd).2] at hz
  have he := (integral_eq_zero_iff_of_nonneg_ae (energy_density_nonneg hp)
    (energy_formula hd).1).mp hz.symm
  have h₀ : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    rw [ae_iff]
    simp
  apply fourier.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [he,h₀,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hn hne
  change r * ‖fourier x r‖^2 = 0 at hr
  rw [hne]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left hn))

#print axioms fourier_velocity
#print axioms energy_formula
#print axioms energy_nonneg
#print axioms energy_pos
end ADM.Slice.Hardy
