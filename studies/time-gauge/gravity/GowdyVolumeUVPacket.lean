import GowdyVolumeUVPacketRay
import GowdyVolumeUVSpeed

/-! # No differentiable vacuum ray for any implementation of the one-pair laws -/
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

theorem Realizes.no_derivative (hU : Realizes U L) (hf : f ≠ 0) (A : ℝ) (z : ℝ → ℂ)
    (hz : ∀ t, ‖z t‖ = 1) :
    ¬DifferentiableAt ℝ (fun t => z t • U A t (tensor f Ω)) A := by
  intro hd
  obtain ⟨c,hc,he⟩ := hU.loss_lower hf A
  have hne : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 := self_mem_nhdsWithin
  obtain ⟨h,hh,hn,hl⟩ := (he.and (hne.and
    ((slow_square hd).eventually (gt_mem_nhds hc)))).exists
  let x := z (A+h) • U A (A+h) (tensor f Ω) - z A • U A A (tensor f Ω)
  have hx : ‖x‖^2 < c * |h| := (div_lt_iff₀ (abs_pos.mpr hn)).mp hl
  have hu := reject_le x
  unfold x at hu hx
  rw [hU.implements.propagates.self] at hx
  rw [hU.implements.propagates.self,map_sub,map_smul,map_smul,reject_tensor,smul_zero,
    sub_zero,norm_smul,hz,one_mul] at hu
  exact (not_lt.mpr (hh.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2))) hx

theorem Propagates.no_derivative (hU : Propagates U) (hf : f ≠ 0) (A : ℝ) (z : ℝ → ℂ)
    (hz : ∀ t, ‖z t‖ = 1) :
    ¬DifferentiableAt ℝ (fun t => z t • U A t (tensor f Ω)) A := by
  obtain ⟨_,he⟩ := hU.implements.realizes
  exact he.no_derivative hf A z hz

theorem flow_vacuum_rough (r : ℝ → ℝ) (hf : f ≠ 0) (A : ℝ) :
    ¬DifferentiableAt ℝ (fun t => flow r A t (tensor f Ω)) A := by
  simpa only [one_smul] using (realizes_flow r).no_derivative hf A (fun _ => 1)
    (fun _ => norm_one)

theorem rate_identity (k A : ℝ) : lossCoeff k A = Real.pi * |k| * logCoeff A := by
  unfold lossCoeff logCoeff
  field_simp

#print axioms Realizes.no_derivative
#print axioms Propagates.no_derivative
#print axioms flow_vacuum_rough
#print axioms rate_identity

end ADM.Gowdy.VolumeUV
