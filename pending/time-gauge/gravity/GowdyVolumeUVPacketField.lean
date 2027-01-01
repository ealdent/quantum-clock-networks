import GowdyVolumeUVPacketBase
import GowdyVolumeUVWeight
import GowdyVolumeUVFullLaw

/-! # The integrable loss at each step and its pointwise slope -/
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

theorem Realizes.lost_eq (hU : Realizes U L) (f : Weyl.H) (A h : ℝ) :
    lost U f A h = ∫ k : ℝ, lossField f A h k := by
  rw [lost,← integral_norm_sq]
  exact integral_congr_ae (hU.rejected f A h)

theorem field_integrable (f : Weyl.H) (A h : ℝ) : Integrable (lossField f A h) :=
  (integrable_norm_sq _).congr ((realizes_flow (fun _ => 0)).rejected f A h)

theorem field_nonneg (f : Weyl.H) (A h : ℝ) : ∀ᵐ k : ℝ, 0 ≤ lossField f A h k :=
  Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (survival_mem ..).2)

theorem weight_nonneg (f : Weyl.H) (A : ℝ) : ∀ᵐ k : ℝ, 0 ≤ weight f A k :=
  Eventually.of_forall fun _ => by unfold weight lossCoeff; positivity

theorem weight_meas (f : Weyl.H) (A : ℝ) : AEStronglyMeasurable (weight f A) volume := by
  unfold weight lossCoeff
  exact (integrable_norm_sq f).aestronglyMeasurable.mul
    (show Continuous (fun k : ℝ => |k| * Real.exp (-A) / 32) by fun_prop).aestronglyMeasurable

theorem field_slope (f : Weyl.H) (A : ℝ) :
    ∀ᵐ k : ℝ, Tendsto (fun h => lossField f A h k / |h|) (𝓝[≠] 0) (𝓝 (weight f A k)) := by
  filter_upwards [k_nonzero] with k hk
  simpa only [weight,lossField,mul_div_assoc] using (survival_cusp hk A).const_mul (‖f k‖^2)

theorem field_majorant (f : Weyl.H) (A : ℝ) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ k : ℝ,
      lossField f A h k ≤ C * (weight f A k * |h|) := by
  obtain ⟨D,_,hd⟩ := survival_weight A
  refine ⟨32*D/Real.exp (-A),?_⟩
  have hh : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 :=
    (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds).eventually
      (ge_mem_nhds zero_lt_one)
  filter_upwards [hh] with h hb
  filter_upwards [k_nonzero] with k hk
  unfold weight lossField lossCoeff
  refine (mul_le_mul_of_nonneg_left (hd hk hb) (sq_nonneg ‖f k‖)).trans_eq ?_
  field_simp

#print axioms Realizes.lost_eq
#print axioms field_integrable
#print axioms field_nonneg
#print axioms weight_nonneg
#print axioms weight_meas
#print axioms field_slope
#print axioms field_majorant

end ADM.Gowdy.VolumeUV
