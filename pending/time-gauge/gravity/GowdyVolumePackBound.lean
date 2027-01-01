import GowdyVolumePackBase
import GowdyVolumeTraceDerivative

/-! # Position bounds independent of the momentum carrier

Recentering a unit-width support interval places the packet in the
symmetric band of radius one half. A momentum translation leaves all
Fourier norms unchanged, hence the sharp density bound 1/(2π) for
every unit vector with that support. -/

noncomputable section
namespace ADM.Gowdy.VolumePack
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier tensor)
open ArealWindow (event law)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s t l r : ℝ} {v : E} {x : Kin E}
variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem OnInterval.centered (hx : OnInterval s x) :
    Band (1/2) (History.shift (-(s+1/2)) x) := by
  have he := hx.shift (-(s+1/2))
  rw [show s + -(s+1/2) = -(1/2) by ring] at he
  simpa only [OnInterval,Band,show -(1/2:ℝ)+1 = 1/2 by norm_num] using he

theorem OnInterval.trace_sq (hx : OnInterval s x) (q : ℝ) :
    ‖T (|s|+1) q x‖^2 ≤ ‖x‖^2 / (2*Real.pi) := by
  let a := -(s+1/2)
  have he : (fun r => ‖T (|s|+1) r x‖) = fun r => ‖T (1/2) r (History.shift a x)‖ := by
    apply ((T_continuous (|s|+1) x).norm.ae_eq_iff_eq volume
      (T_continuous (1/2) (History.shift a x)).norm).mp
    filter_upwards [T_ae hx.band,T_ae hx.centered,ArealFourier.fourier_shift_ae a x]
      with r hr ht hu
    change fourier (History.shift a x) r = T (1/2) r (History.shift a x) at ht
    rw [← hr,← ht,hu,norm_smul,Weyl.phase_norm,one_mul]
  rw [congrFun he q]
  refine (pow_le_pow_left₀ (norm_nonneg _) (T_bound (1/2) q (History.shift a x)) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity),LinearIsometryEquiv.norm_map]
  ring

theorem OnInterval.event_bound (hx : OnInterval s x) {S : Set ℝ}
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    ‖event hS (fourier x)‖^2 ≤ volume.real S / (2*Real.pi) * ‖x‖^2 := by
  rw [VolumeTrace.probability hS hx.band]
  refine (setIntegral_mono_on (T_integrable_sq hx.band).integrableOn
    (integrableOn_const (C := ‖x‖^2 / (2*Real.pi)) hf) hS
    (fun q _ => hx.trace_sq q)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  ring

theorem OnInterval.interval_bound (hx : OnInterval s x) (hlr : l ≤ r) :
    ‖event (measurableSet_Ioc (a := l) (b := r)) (fourier x)‖^2 ≤
      (r-l)/(2*Real.pi) * ‖x‖^2 := by
  have hf : volume (Ioc l r) ≠ ⊤ := by rw [Real.volume_Ioc]; finiteness
  simpa only [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlr)] using
    hx.event_bound measurableSet_Ioc hf

theorem OnInterval.law_bound (hx : OnInterval s x) (hn : ‖x‖ = 1) (hlr : l ≤ r) :
    (law (fourier x)).real (Ioc l r) ≤ (r-l)/(2*Real.pi) := by
  rw [measureReal_def,ArealWindow.law_apply measurableSet_Ioc,ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa only [hn,one_pow,mul_one] using hx.interval_bound hlr

#print axioms OnInterval.centered
#print axioms OnInterval.trace_sq
#print axioms OnInterval.event_bound
#print axioms OnInterval.interval_bound
#print axioms OnInterval.law_bound

end ADM.Gowdy.VolumePack
