import GowdyVolumeUVCdf
import GowdyVolumeTraceDerivative

/-! # Detector density for a scalar packet times a fixed unit vector

The compact momentum band gives a continuous Fourier integral. Its squared
norm is the derivative of the threshold probability for every detector
position, independently of the unit vector in the other factor.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVDensity
open Filter Set MeasureTheory
open ArealFourier (tensor tensor_norm tensor_ae)
open VolumeUVCdf (cdf cdf_rise cdf_shift)
open VolumeTrace (Band T T_continuous T_tensor)
open scoped Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Ω : E} {f : Weyl.H} {K : ℝ}

private theorem band (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    Band K f := by
  filter_upwards [hs] with k hk hm
  exact hk (lt_of_not_ge fun h => hm (abs_le.mp h))

omit [CompleteSpace E] in
private theorem tensor_band (Ω : E) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    Band K (tensor f Ω) := by
  filter_upwards [band hs, tensor_ae f Ω] with k hk he hm
  rw [he,hk hm,zero_smul]

private theorem trace_norm (hΩ : ‖Ω‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (c : ℝ) :
    ‖T K c (tensor f Ω)‖ = ‖Weyl.integralF f c‖ := by
  rw [T_tensor,(band hs).cut_eq,norm_smul,hΩ,mul_one]

theorem derivative (hΩ : ‖Ω‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (c : ℝ) :
    HasDerivAt (cdf (tensor f Ω)) (‖Weyl.integralF f c‖^2) c := by
  rw [← trace_norm hΩ hs c]
  exact VolumeTrace.derivative (tensor_band Ω hs) c

theorem regular (hΩ : ‖Ω‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ c, 0 ≤ ρ c) ∧
      ∀ c, HasDerivAt (cdf (tensor f Ω)) (ρ c) c := by
  refine ⟨fun c => ‖Weyl.integralF f c‖^2, ?_, fun _ => sq_nonneg _, derivative hΩ hs⟩
  have hc := (T_continuous K (tensor f Ω)).norm.pow 2
  simpa only [trace_norm hΩ hs] using hc

theorem rises (hΩ : ‖Ω‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1) :
    ∃ c r : ℝ, 0 < r ∧ HasDerivAt (cdf (tensor f Ω)) r c := by
  obtain ⟨a,B,hB,ha⟩ := cdf_rise (x := tensor f Ω) (by rw [tensor_norm,hf,hΩ,one_mul])
  obtain ⟨ρ,_,_,hd⟩ := regular hΩ hs
  have hab : a < a + B := lt_add_of_pos_right _ hB
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope (cdf (tensor f Ω)) ρ hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  exact ⟨c,ρ c,hc.symm ▸ div_pos (sub_pos.mpr ha) (sub_pos.mpr hab),hd c⟩

#print axioms derivative
#print axioms regular
#print axioms rises

end ADM.Gowdy.VolumeUVDensity
