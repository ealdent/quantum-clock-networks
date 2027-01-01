import GowdyVolumeUVSpeedLimit
import GowdyVolumeUVDensity

/-! # A fixed band packet and a prescribed threshold at every launch -/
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

def volumeChange (U : ℝ → ℝ → Op State) (f : Weyl.H) (A c h : ℝ) : ℝ :=
  cdf (U A (A+h) (tensor f Ω)) c - cdf (tensor f Ω) c

theorem Realizes.response (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1)
    {c r : ℝ} (hd : HasDerivAt (cdf (tensor f Ω)) r c) :
    Tendsto (fun h => volumeChange U f A c h / (h * scaleLog h))
      (𝓝[≠] 0) (𝓝 (r * logCoeff A)) := by
  obtain ⟨C,_,he⟩ := hU.cdf_drift hL hs hf
  exact log_transfer (A := A) (C := C) (y := fun h => cdf (U A (A+h) (tensor f Ω)) c) hd
    (he.mono fun _ hh => hh c)

theorem Realizes.detector_law (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1) (c : ℝ) :
    Tendsto (fun h => volumeChange U f A c h / (h * scaleLog h))
      (𝓝[≠] 0) (𝓝 (‖Weyl.integralF f c‖^2 * logCoeff A)) :=
  hU.response hL hs hf (VolumeUVDensity.derivative vacuum_unit hs c)

theorem Realizes.fixed_packet (hU : Realizes U L)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1) :
    ∃ c : ℝ, ∀ A : ℝ, FiniteRate L A f →
      Tendsto (fun h => volumeChange U f A c h / h) (𝓝[≠] 0) atTop := by
  obtain ⟨c,r,hr,hd⟩ := VolumeUVDensity.rises vacuum_unit hs hf
  exact ⟨c,fun A hL => log_infinite (F := volumeChange U f A c)
    (mul_pos hr (logCoeff_pos A)) (hU.response hL hs hf hd)⟩

theorem on_band {l u : ℝ} (hs : ∀ᵐ k : ℝ, k ∉ Set.Icc l u → f k = 0) :
    ∀ᵐ k : ℝ, max (-l) u < |k| → f k = 0 := by
  filter_upwards [hs] with k hk he
  apply hk
  intro hm
  exact he.not_ge (abs_le.mpr ⟨by linarith [hm.1,le_max_left (-l) u],
    hm.2.trans (le_max_right _ _)⟩)

/-- Choose the packet before choosing a launch or a finite phase rate. -/
theorem universal_packet {l u : ℝ} (hlu : l < u) (c : ℝ) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Set.Icc l u → f k = 0) ∧
      ∀ (U : ℝ → ℝ → Op State) (L : ℝ → ℝ → ℂ) (A : ℝ), Realizes U L → FiniteRate L A f →
        Tendsto (fun h => volumeChange U f A c h / h) (𝓝[≠] 0) atTop := by
  obtain ⟨f,hf,hs,r,hr,hd⟩ := VolumeUVDensity.prescribed vacuum_unit hlu c
  exact ⟨f,hf,hs,fun U _ A hU hL => log_infinite (F := volumeChange U f A c)
    (mul_pos hr (logCoeff_pos A)) (hU.response hL (on_band hs) hf hd)⟩

theorem universal_affine {l u : ℝ} (hlu : l < u) (c : ℝ) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Set.Icc l u → f k = 0) ∧
      ∀ s A : ℝ,
        Tendsto (fun h => volumeChange (flow (fun t => s*t)) f A c h / h) (𝓝[≠] 0) atTop := by
  obtain ⟨f,hf,hs,he⟩ := universal_packet hlu c
  exact ⟨f,hf,hs,fun s A => he _ _ A (realizes_flow _) (affine_rate (on_band hs) s A)⟩

#print axioms volumeChange
#print axioms Realizes.response
#print axioms Realizes.detector_law
#print axioms Realizes.fixed_packet
#print axioms on_band
#print axioms universal_packet
#print axioms universal_affine

end ADM.Gowdy.VolumeUV
