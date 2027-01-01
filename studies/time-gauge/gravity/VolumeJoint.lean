import VolumeJointData

/-! # Completion of the joint log-volume and shape measurement -/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

variable {v κ q : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem jointCore_ae (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    ⇑(jointCore ν hv hq κ f) =ᵐ[logProduct ν] frame f :=
  (frame_mem ν hv hq f).coeFn_toLp

theorem jointCore_norm (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    ‖jointCore ν hv hq κ f‖^2 = ∫ s, ‖observe hv hq κ s (position 0 f)‖^2 ∂ν := by
  rw [output_norm]
  have he : (∫ p, ‖jointCore ν hv hq κ f p‖^2 ∂logProduct ν) =
      ∫ p, ‖frame f p‖^2 ∂logProduct ν := by
    apply integral_congr_ae
    filter_upwards [jointCore_ae ν hv hq f] with p hp
    rw [hp]
  rw [he,integral_prod _ (frame_integrable ν hv hq f)]
  simp only [frame_norm hv hq]

theorem jointCore_bound (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    ‖jointCore ν hv hq κ f‖ ≤ 1 * ‖position 0 f‖ := by
  have h : (∫ s, ‖observe hv hq κ s (position 0 f)‖^2 ∂ν) ≤
      ∫ _ : ℝ, ‖position 0 f‖^2 ∂ν :=
    integral_mono (slice_integrable ν hv hq κ _) (integrable_const _)
      (fun s => pow_le_pow_left₀ (norm_nonneg _) (observe_bound hv hq κ s _) 2)
  rw [← jointCore_norm,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [one_mul]
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem joint_exists (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) :
    ∃ J : H →L[ℂ] Output (logProduct ν), ∀ f : KG.State v (U κ q) κ,
      J (position 0 f) = jointCore ν hv hq κ f :=
  extend_of_bound _ _ 1 (position_dense hv (U_c1 κ q) κ) (jointCore_bound ν hv hq)

def joint (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) : H →L[ℂ] Output (logProduct ν) :=
  (joint_exists ν hv hq κ).choose

theorem joint_position (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ) :
    joint ν hv hq κ (position 0 f) = jointCore ν hv hq κ f :=
  (joint_exists ν hv hq κ).choose_spec f

theorem joint_bound (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (w : H) :
    ‖joint ν hv hq κ w‖ ≤ ‖w‖ := by
  refine (position_dense hv (U_c1 κ q) κ).induction_on w ?_ ?_
  · exact isClosed_le (joint ν hv hq κ).continuous.norm continuous_norm
  · intro f
    rw [joint_position]
    simpa only [one_mul] using jointCore_bound ν hv hq f

theorem joint_rectangle_core (hv : v ≠ 0) (hq : 0 ≤ q) (f : KG.State v (U κ q) κ)
    {A S : Set ℝ} (ha : MeasurableSet A) (hs : MeasurableSet S) :
    ‖project (logProduct ν) (ha.prod hs) (joint ν hv hq κ (position 0 f))‖^2 =
    ∫ t in A, ‖project volume hs (observe hv hq κ t (position 0 f))‖^2 ∂ν := by
  rw [project_square,joint_position]
  calc
    _ = ∫ p in A ×ˢ S, ‖frame f p‖^2 ∂logProduct ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (jointCore_ae ν hv hq f)] with p hp
      rw [hp]
    _ = _ := by
      rw [setIntegral_prod _ (frame_integrable ν hv hq f).integrableOn]
      simp only [frame_sq hv hq,project_square]

#print axioms jointCore_norm
#print axioms jointCore_bound
#print axioms joint_position
#print axioms joint_bound
#print axioms joint_rectangle_core
end ADM.Cone.Volume
