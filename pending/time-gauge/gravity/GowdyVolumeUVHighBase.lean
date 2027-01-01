import GowdyVolumeUVUnique
import GowdyVolumeUVExcited
import GowdyVolumeUVIsolate
import GowdyVolumeUVRun

/-! # Moving a high pair past the full tower -/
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

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem cdf_lift (W : Op E) (x : Kin E) (c : ℝ) :
    cdf (lift W x) c = cdf x c := by
  have h (y : Kin E) : left c (lift W y) = lift W (left c y) := by
    apply Lp.ext
    filter_upwards [event_ae (measurableSet_Iic (a := c)) (lift W y),
      ArealFree.lift_ae W y,ArealFree.lift_ae W (left c y),
      event_ae (measurableSet_Iic (a := c)) y] with k ha hb hd he
    rw [hd,left,he,ha]
    by_cases h : k ∈ Set.Iic c
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,hb]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,map_zero]
  rw [cdf,cdf,ArealFourier.fourier_lift,h,LinearIsometryEquiv.norm_map]

theorem cdf_near {x y : ℕ → Kin E} {C : ℝ} (hx : ∀ n, ‖x n‖ = C)
    (hy : ∀ n, ‖y n‖ = C) (h : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (c : ℝ) : Tendsto (fun n => cdf (x n) c - cdf (y n) c) atTop (𝓝 0) := by
  have hd := h.norm.const_mul (C+C)
  rw [norm_zero,mul_zero] at hd
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by
    simpa only [hx n,hy n] using VolumeUVCdf.cdf_difference (x n) (y n) c) hd

end

theorem transit_top {a b : ℝ} (h : a < b) : Tendsto (transit a b) atTop atTop := by
  have h₁ := (tendsto_atTop_add_const_right atTop (1:ℝ)
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact (h₁.const_mul_atTop (show (0:ℝ) < 8*Real.pi by positivity)).atTop_mul_const
    (sub_pos.mpr (Real.exp_lt_exp.mpr h))

theorem tower_excited {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    Tendsto (fun n : ℕ => tower k a b (excite n Ω) -
      phase (-(transit a b n / k)) • excite n (tower k a b Ω)) atTop (𝓝 0) := by
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (excite_tendsto k a b (fun n => phase (-(transit a b n / k)))
      (fun _ => phase_norm _) (dressed_excited hk a b))

#print axioms cdf_lift
#print axioms cdf_near
#print axioms transit_top
#print axioms tower_excited

end ADM.Gowdy.VolumeUV
