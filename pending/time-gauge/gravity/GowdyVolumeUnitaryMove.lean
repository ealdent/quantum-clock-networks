import GowdyVolumeUnitaryEvent
import GowdyVolumeSpan

/-! # Launch at any area and volume displacement on the strong domain -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

open ArealFree (W)
open VolumeSpan (modulate_times modulate_band)

theorem launch (a c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    ⇑(chart G c ((history A).U a 0 x)) =ᵐ[volume]
      fun b => WithLp.toLp 2 (VolumeChart.f A R a x b c,VolumeChart.g G R a z b c) := by
  filter_upwards [chart_ae G c hR (preserved A a 0 hz) (band_preserved A a 0 hx)
    (band_preserved A a 0 hb)] with b h
  rw [h,pair,f_launch,g_launch]

theorem covariance (c d : ℝ) (x : Kin E) :
    chart G c (W 0 d x) = chart G (c-d) x := by
  refine core_dense.denseRange_val.induction_on (p := fun y =>
    chart G c (W 0 d y) = chart G (c-d) y) x
      (isClosed_eq ((chart G c).continuous.comp (W 0 d).continuous)
        (chart G (c-d)).continuous) ?_
  intro v
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  apply Lp.ext
  filter_upwards [chart_ae G c hR (modulate_times d hz) (modulate_band d hx) (modulate_band d hb),
    chart_ae G (c-d) hR hz hx hb] with b h h'
  rw [h,h',pair,pair,f_modulate,g_modulate]

theorem velocity (c : ℝ) (hz : TimesK x z) :
    HasDerivAt (fun d => chart G d x) ((-Complex.I) • chart G c z) c := by
  have he (d : ℝ) (v : Kin E) : chart G 0 (byVolume.U 0 d v) = chart G d v := by
    change chart G 0 (W 0 (0-d) v) = _
    rw [covariance,sub_sub_cancel]
  have h := VolumeFlow.compose (chart G 0).toContinuousLinearMap (volume_rate 0 c hz)
  change HasDerivAt (fun d => chart G 0 (byVolume.U 0 d x))
    (chart G 0 ((-Complex.I) • byVolume.U 0 c z)) c at h
  rw [map_smul,he] at h
  simp_rw [he] at h
  exact h

#print axioms launch
#print axioms covariance
#print axioms velocity

end ADM.Gowdy.VolumeUnitary
