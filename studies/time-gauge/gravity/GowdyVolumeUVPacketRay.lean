import GowdyVolumeUVPacketLimit

/-! # Radiation departure cannot be absorbed by retuning the scale or its phase -/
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

theorem Realizes.loss_lower (hU : Realizes U L) (hf : f ≠ 0) (A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, c * |h| ≤ lost U f A h := by
  suffices ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, c ≤ lost U f A h / |h| by
    obtain ⟨c,hc,he⟩ := this
    refine ⟨c,hc,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with h hh hn
    exact (le_div_iff₀ (abs_pos.mpr hn)).mp hh
  by_cases hi : Integrable (momentDensity f)
  · have hp := mul_pos (by positivity : 0 < Real.exp (-A) / 32) (moment_pos hf hi)
    exact ⟨_,half_pos hp,((hU.finite_loss hi A).eventually (le_mem_nhds
      (half_lt_self hp)))⟩
  · exact ⟨1,one_pos,(hU.infinite_loss hi A).eventually (eventually_ge_atTop 1)⟩

theorem distance_vacuum (x : State) (g : Weyl.H) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖reject x‖ ≤ ‖z • x - tensor g Ω‖ := by
  have he := reject_le (z • x - tensor g Ω)
  rwa [map_sub,map_smul,reject_tensor,sub_zero,norm_smul,hz,one_mul] at he

theorem Realizes.rough (hU : Realizes U L) (hf : f ≠ 0) (A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ (g : Weyl.H) (z : ℂ), ‖z‖ = 1 →
      c * |h| ≤ ‖z • U A (A+h) (tensor f Ω) - tensor g Ω‖^2 := by
  obtain ⟨c,hc,he⟩ := hU.loss_lower hf A
  exact ⟨c,hc,he.mono fun _ hh g _ hz =>
    hh.trans (pow_le_pow_left₀ (norm_nonneg _) (distance_vacuum _ g hz) _)⟩

theorem slow_square {x : ℝ → State} (hx : DifferentiableAt ℝ x A) :
    Tendsto (fun h => ‖x (A+h) - x A‖^2 / |h|) (𝓝[≠] 0) (𝓝 0) := by
  have hu : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds
  have he := (hx.hasDerivAt.tendsto_slope_zero.norm.pow 2).mul hu
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hn
  have hh : |h| ≠ 0 := abs_ne_zero.mpr hn
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  field_simp

#print axioms Realizes.loss_lower
#print axioms distance_vacuum
#print axioms Realizes.rough
#print axioms slow_square

end ADM.Gowdy.VolumeUV
