import GowdyVolumeUVSpeedBase

/-! # The coherent displacement and the vacuum projection error -/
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

theorem Realizes.drift_error (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ m : ℕ, 0 < m →
      |h| ≤ 1/(m:ℝ) → 1/(m:ℝ) ≤ 2*|h| →
      ∀ᵐ k : ℝ, ‖⟪Ω,U A (A+h) (tensor f Ω) k⟫_ℂ - phase (k * (-drift A h m)) * f k‖ ≤
        C * |h| * ‖f k‖ := by
  obtain ⟨R,hR,hr⟩ := hL
  obtain ⟨D,hD,hd⟩ := short_from A K
  refine ⟨2*D+R,by positivity,?_⟩
  filter_upwards [hr] with h hh
  intro m hm hlo hhi
  have hb : |h| ≤ 1 := hlo.trans (one_div_le_one_div_of_le zero_lt_one
    (Nat.one_le_cast.mpr hm) |>.trans (le_of_eq (div_one _)))
  filter_upwards [k_nonzero,hU.action A (A+h) (tensor f Ω),hU.unit_pair A (A+h),
    tensor_ae f Ω,hs,hh] with k hk he hu ht hK hrk
  rw [he,ht,map_smul,inner_smul_right,inner_smul_right,mul_comm (f k),← mul_assoc,
    ← sub_mul,norm_mul]
  by_cases hf : f k = 0
  · rw [hf,norm_zero,mul_zero,mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ha := hd hm (show |(0:ℝ)| ≤ 1 by simp) hb (by rwa [sub_zero]) hk
    (le_of_not_gt (mt hK hf))
  rw [add_zero] at ha
  rw [drift,mul_neg]
  refine (phased_error hu (hrk hf) ha).trans ?_
  have hw := mul_le_mul_of_nonneg_left hhi hD.le
  rw [← mul_div_assoc,mul_one] at hw
  linarith only [hw]

#print axioms Realizes.drift_error

end ADM.Gowdy.VolumeUV
