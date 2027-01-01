import GowdyVolumePackBound
import GowdyVolumePackDivision
import GowdyVolumePackLaw

/-! # Unit-width carriers and propagation

The unshifted Fourier threshold saturates the pointwise bound for
the flat momentum packet. After log-area evolution the interval
support is unchanged, so the same bound applies at every log area. -/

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

theorem X_zero (v : E) (s : ℝ) :
    T (|s|+1) 0 (X v s) = (((Real.sqrt (2*Real.pi))⁻¹:ℝ):ℂ) • v := by
  have he : (∫ k : ℝ, Weyl.phase (-0*k) • X v s k) = ∫ _ in Icc s (s+1), v := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [X_ae v s] with k hk
    rw [neg_zero,zero_mul,Weyl.phase_zero,one_smul,hk]
    by_cases hm : k ∈ Icc s (s+1)
    · rw [indicator_of_mem hm,if_pos hm]
    rw [indicator_of_notMem hm,if_neg hm]
  rw [T_integral (X_band v s),he,setIntegral_const,Real.volume_real_Icc]
  simp

theorem X_saturates (v : E) (s : ℝ) :
    ‖T (|s|+1) 0 (X v s)‖^2 = ‖X v s‖^2 / (2*Real.pi) := by
  rw [X_zero,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),X_norm,inv_mul_eq_div]

theorem OnInterval.evolve (hx : OnInterval s x) (A : Model E) (a b : ℝ) :
    OnInterval s ((history A).U a b x) := by
  change OnInterval s (VolumeFlow.total A a b x)
  filter_upwards [hx,total_ae A a b x] with k hk he h
  rw [he,hk h,map_zero,smul_zero]

theorem OnInterval.slice_bound (hx : OnInterval s x) (A : Model E) (b : ℝ)
    (hn : ‖x‖ = 1) (hlr : l ≤ r) :
    (law (slice A b x)).real (Ioc l r) ≤ (r-l)/(2*Real.pi) := by
  rw [slice_apply]
  exact (hx.evolve A 0 b).law_bound ((LinearIsometryEquiv.norm_map _ _).trans hn) hlr

theorem OnInterval.below_bound (hx : OnInterval s x) (A : Model E) (b : ℝ)
    (hlr : l ≤ r) :
    VolumeEscape.below A x b r - VolumeEscape.below A x b l ≤
      (r-l)/(2*Real.pi) * ‖x‖^2 := by
  rw [← VolumeEscape.below_integral A hx.band,intervalIntegral.integral_of_le hlr,
    ← VolumeTrace.probability measurableSet_Ioc (hx.evolve A 0 b).band]
  simpa only [LinearIsometryEquiv.norm_map] using (hx.evolve A 0 b).interval_bound hlr

#print axioms X_zero
#print axioms X_saturates
#print axioms OnInterval.evolve
#print axioms OnInterval.slice_bound
#print axioms OnInterval.below_bound

end ADM.Gowdy.VolumePack
