import GowdyVolumeTightTravel

/-! # Quantitative bounds for the reciprocal phase

The scalar history contains an additional positive linear drift.
Removing that drift only weakens the outward tail estimates. A
single momentum cutoff and a single travel distance work for all
parameters in the chosen bounded interval. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {R a b l r t d M : ℝ}

theorem below_run (x : Kin E) (t c : ℝ) :
    below (scalar E) x t c = mass (c - 3/4*t) (run t x) := by
  rw [below,slice_apply]
  change ‖left c (fourier (VolumeFlow.total (scalar E) 0 t x))‖^2 = _
  rw [VolumeFlow.total,LinearIsometryEquiv.trans_apply,sub_zero,
    ← VolumeShift.shift_fourier,left_shift,LinearIsometryEquiv.norm_map]
  rfl

theorem mass_mono (x : Kin E) (hlr : l ≤ r) : mass l x ≤ mass r x :=
  pow_le_pow_left₀ (norm_nonneg _)
    (ArealWindow.event_mono _ _ (Iic_subset_Iic.mpr hlr) _) _

theorem partition (x : Kin E) (c : ℝ) :
    mass c x + ‖right c (fourier x)‖^2 = ‖x‖^2 := by
  rw [mass,VolumeFlow.partition,LinearIsometryEquiv.norm_map]

theorem lower_bound (hM : 0 ≤ M) (ht : -M ≤ t) (hlr : l < r)
    (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖left l (fourier (run t x))‖^2 ≤ ‖left r (fourier x)‖^2 +
      4*‖cut d x‖ + M*budget d/(r-l) := by
  have h := travel (neg_nonpos.mpr hM) hlr hd hx
  rw [below_run,below_run,VolumeSubtract.run_zero,mul_zero,sub_zero,zero_sub,neg_neg] at h
  exact (VolumeSubtract.mass_antitone l x ht).trans
    ((mass_mono (run (-M) x) (by linarith : l ≤ l - 3/4 * -M)).trans h)

theorem upper_bound (hM : 0 ≤ M) (ht : t ≤ M) (hlr : l < r)
    (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖right r (fourier (run t x))‖^2 ≤ ‖right l (fourier x)‖^2 +
      4*‖cut d x‖ + M*budget d/(r-l) := by
  have h := travel hM hlr hd hx
  rw [below_run,below_run,VolumeSubtract.run_zero,mul_zero,sub_zero,sub_zero] at h
  have hm : mass (r - 3/4*M) (run M x) ≤ mass r (run t x) :=
    (mass_mono (run M x) (by linarith : r - 3/4*M ≤ r)).trans
      (VolumeSubtract.mass_antitone r x ht)
  have he := partition (run t x) r
  rw [LinearIsometryEquiv.norm_map] at he
  linarith only [h,hm,he,partition x l]

theorem scale_error (x : Kin E) (t R : ℝ) :
    ‖run t x - cut R (run t x)‖ = ‖x - cut R x‖ := by
  have he : cut R (run t x) = run t (cut R x) := by
    apply Lp.ext
    filter_upwards [cut_ae R (run t x),cut_ae R x,VolumeSubtract.run_ae t x,
      VolumeSubtract.run_ae t (cut R x)] with k h₁ h₂ h₃ h₄
    rw [h₁,h₄,h₂]
    by_cases hk : k ∈ Icc (-R) R
    · rw [indicator_of_mem hk,indicator_of_mem hk,h₃]
    rw [indicator_of_notMem hk,indicator_of_notMem hk,smul_zero]
  rw [he,← map_sub,LinearIsometryEquiv.norm_map]

#print axioms below_run
#print axioms mass_mono
#print axioms partition
#print axioms lower_bound
#print axioms upper_bound
#print axioms scale_error

end ADM.Gowdy.VolumeTight
