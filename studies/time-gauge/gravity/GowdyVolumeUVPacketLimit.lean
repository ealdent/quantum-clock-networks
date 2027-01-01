import GowdyVolumeUVPacketField

/-! # Sharp packet loss in both first-moment regimes -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
open VolumeUVZeno (P P_ae)

def momentDensity (f : Weyl.H) (k : ℝ) : ℝ := |k| * ‖f k‖^2

theorem weight_scaled (f : Weyl.H) (A : ℝ) :
    weight f A = fun k => Real.exp (-A) / 32 * momentDensity f k := by
  funext k
  unfold weight lossCoeff momentDensity
  ring

theorem weight_iff (f : Weyl.H) (A : ℝ) :
    Integrable (weight f A) ↔ Integrable (momentDensity f) := by
  rw [weight_scaled]
  refine ⟨fun h => ?_,fun h => h.const_mul _⟩
  have hc : Real.exp (-A) / 32 ≠ 0 := by positivity
  have he := h.const_mul (Real.exp (-A) / 32)⁻¹
  simpa only [inv_mul_cancel_left₀ hc] using he

theorem moment_pos (hf : f ≠ 0) (hi : Integrable (momentDensity f)) :
    0 < ∫ k : ℝ, momentDensity f k := by
  have hn : ∀ k, 0 ≤ momentDensity f k := fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hn) fun he => hf ?_
  have ht := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  apply Lp.ext
  filter_upwards [ht,k_nonzero,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk hkn hz
  rw [hz]
  change f k = 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hk).resolve_left (abs_ne_zero.mpr hkn)))

theorem Realizes.finite_loss (hU : Realizes U L) (hi : Integrable (momentDensity f)) (A : ℝ) :
    Tendsto (fun h => lost U f A h / |h|) (𝓝[≠] 0)
      (𝓝 (Real.exp (-A) / 32 * ∫ k : ℝ, momentDensity f k)) := by
  have he := VolumeUVFullLaw.finite (field_integrable f A) (field_nonneg f A)
    (weight_nonneg f A) (weight_meas f A) (field_slope f A)
    ((weight_iff f A).mpr hi) (field_majorant f A)
  rw [weight_scaled,integral_const_mul] at he
  simpa only [hU.lost_eq] using he

theorem Realizes.infinite_loss (hU : Realizes U L) (hi : ¬Integrable (momentDensity f)) (A : ℝ) :
    Tendsto (fun h => lost U f A h / |h|) (𝓝[≠] 0) atTop := by
  simp only [hU.lost_eq]
  exact VolumeUVFullLaw.infinite (field_integrable f A) (field_nonneg f A)
    (weight_nonneg f A) (weight_meas f A) (field_slope f A)
    (mt (weight_iff f A).mp hi)

#print axioms momentDensity
#print axioms weight_scaled
#print axioms weight_iff
#print axioms moment_pos
#print axioms Realizes.finite_loss
#print axioms Realizes.infinite_loss

end ADM.Gowdy.VolumeUV
