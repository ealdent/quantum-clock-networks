import GowdyVolumeUVDensityBase
import GowdyVolumeUVReverseBand

/-! # Positive derivative at a prescribed detector position

Momentum modulation translates the detector law without changing the
norm or the momentum band. This moves a point of strict increase to any
chosen position.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVDensity
open Filter Set MeasureTheory
open ArealFourier (tensor)
open VolumeUVCdf (cdf cdf_shift)
open scoped Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Ω : E} {l u : ℝ}

theorem prescribed (hΩ : ‖Ω‖ = 1) (hlu : l < u) (c : ℝ) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → g k = 0) ∧
      ∃ r : ℝ, 0 < r ∧ HasDerivAt (cdf (tensor g Ω)) r c := by
  obtain ⟨f,hf,hs⟩ := VolumeUV.packet_exists hlu
  have hb : ∀ᵐ k : ℝ, max (-l) u < |k| → f k = 0 := by
    filter_upwards [hs] with k hk he
    apply hk
    intro hm
    apply he.not_ge
    exact abs_le.mpr ⟨by linarith [hm.1,le_max_left (-l) u],hm.2.trans (le_max_right _ _)⟩
  obtain ⟨a,r,hr,hd⟩ := rises hΩ hb hf
  refine ⟨Weyl.W 0 (c-a) f, ((Weyl.W _ _).norm_map _).trans hf, ?_, r, hr, ?_⟩
  · filter_upwards [Weyl.W_ae 0 (c-a) f,hs] with k h h' he
    rw [h,Weyl.action,sub_zero,h' he,mul_zero]
  have he : cdf (tensor (Weyl.W 0 (c-a) f) Ω) =
      cdf (tensor f Ω) ∘ (fun t : ℝ => t - (c-a)) := by
    funext t
    rw [← ArealFourier.W_tensor, cdf_shift, Function.comp_apply]
  rw [he]
  have h : HasDerivAt (cdf (tensor f Ω)) r (c - (c-a)) := by
    rwa [sub_sub_cancel]
  simpa only [mul_one] using h.comp c ((hasDerivAt_id' c).sub_const (c-a))

#print axioms prescribed

end ADM.Gowdy.VolumeUVDensity
