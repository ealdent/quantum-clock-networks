import GowdyVolumeUVHighLimit

/-! # One excited pair gives one-sided escape at every fixed nonzero time -/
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
open VolumeSubtract (run run_ae)
open ArealWindow (event_ae)
open VolumeFlow (left)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {a b : ℝ}

theorem excited_input (n : ℕ) (f : Weyl.H) (c : ℝ) :
    cdf (tensor f (excite n Ω)) c = cdf (tensor f Ω) c := by
  rw [← ArealFourier.lift_tensor,cdf_lift]

theorem Realizes.high_prob (h : Realizes U L) (a b : ℝ) (f : Weyl.H) (c : ℝ) :
    Tendsto (fun n => cdf (U a b (tensor f (excite n Ω))) c -
      cdf (run (transit a b n) (U a b (tensor f Ω))) c) atTop (𝓝 0) := by
  have hc := cdf_near (C := ‖f‖)
    (x := fun n => U a b (tensor f (excite n Ω))) (y := highComparison U a b f)
    (fun n => by rw [LinearIsometryEquiv.norm_map,tensor_norm,excite_norm,mul_one])
    (fun n => by simp only [highComparison,LinearIsometryEquiv.norm_map,tensor_norm,
      vacuum_unit,mul_one]) (h.comparison_limit a b f) c
  simpa only [highComparison,cdf_lift] using hc

theorem Implements.high_escape (h : Implements U) (hab : a < b) (f : Weyl.H) (c : ℝ) :
    Tendsto (fun n => cdf (U a b (tensor f (excite n Ω))) c) atTop (𝓝 0) := by
  obtain ⟨_,hL⟩ := h.realizes
  have he : Tendsto (fun n => cdf (run (transit a b n) (U a b (tensor f Ω))) c)
      atTop (𝓝 0) := (VolumeUVRun.escape _ _).comp (transit_top hab)
  simpa only [sub_add_cancel,zero_add] using (hL.high_prob a b f c).add he

theorem Implements.high_retreat (h : Implements U) (hab : b < a) (f : Weyl.H) (c : ℝ) :
    Tendsto (fun n => cdf (U a b (tensor f (excite n Ω))) c) atTop (𝓝 (‖f‖^2)) := by
  obtain ⟨_,hL⟩ := h.realizes
  have ht : Tendsto (transit a b) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp (transit_top hab)).congr' ?_
    filter_upwards with n
    simp only [Function.comp_def,transit]
    ring
  have he : Tendsto (fun n => cdf (run (transit a b n) (U a b (tensor f Ω))) c)
      atTop (𝓝 (‖U a b (tensor f Ω)‖^2)) := (VolumeUVRun.retreat _ _).comp ht
  simpa only [sub_add_cancel,zero_add,LinearIsometryEquiv.norm_map,tensor_norm,
    vacuum_unit,mul_one] using (hL.high_prob a b f c).add he

#print axioms excited_input
#print axioms Realizes.high_prob
#print axioms Implements.high_escape
#print axioms Implements.high_retreat

end ADM.Gowdy.VolumeUV
