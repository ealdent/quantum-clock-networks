import GowdyVolumeRegular
import GowdyVolumeEnvelope

/-! # From a fibre estimate to an integrated bound on the actual clock current -/
noncomputable section
namespace ADM.Gowdy.VolumeSharp
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumePack VolumeTravel VolumeGraph
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : E} {x z : Kin E} {s h t D H : ℝ}

variable (A : Model E)

/-- Only the quadratic form on the prepared wave vectors must be controlled. -/
theorem energy_le (hp : 0 ≤ H) (hz : TimesK z x)
    (hc : ∀ᵐ k : ℝ, (⟪U A k 0 t (x k),A.C t (U A k 0 t (x k))⟫_ℂ).re ≤
      k^2 * (H * ‖x k‖^2)) :
    VolumeTravel.energy A z t ≤ H * ‖x‖^2 := by
  let B := (VolumeChart.canonical A).B t
  have hB (y : E) : ‖B y‖^2 = (⟪y,A.C t y⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← ContinuousLinearMap.adjoint_inner_right]
    rw [show ContinuousLinearMap.adjoint B (B y) = A.C t y from
      (VolumeChart.canonical A).square_apply t y]
    rfl
  have he : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  have hb : ‖Lift B (total A 0 t z)‖ ≤ ‖(Real.sqrt H) • x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he,hc,hz,total_ae A 0 t z,lift_ae B (total A 0 t z),
      Lp.coeFn_smul (Real.sqrt H) x] with k hk hm ht hu hv hw
    rw [hv,hu,map_smul,norm_smul,Weyl.phase_norm,one_mul,hw,Pi.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← hB] at hm
    have hh : B (U A k 0 t (x k)) = (k:ℂ) • B (U A k 0 t (z k)) := by
      rw [← ht,map_smul,map_smul]
    rw [hh,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hm
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hp]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)).mp hm
  rw [VolumeTravel.energy,VolumeRegular.lift_square]
  have hj := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp] at hj
  exact hj

#print axioms energy_le

end ADM.Gowdy.VolumeSharp
