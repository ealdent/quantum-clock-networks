import VolumeJoint

/-! # Continuous conditional laws from one positive joint measurement -/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1020000

variable {v κ q : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {A S : Set ℝ}

theorem marginal_continuous (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (A : Set ℝ)
    (hs : MeasurableSet S) :
    Continuous (fun w : H => ∫ t in A, ‖project volume hs (observe hv hq κ t w)‖^2 ∂ν) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun u t => ‖project volume hs (observe hv hq κ t u)‖^2)
    (μ := ν.restrict A) (fun _ => (‖w‖+1)^2) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun u =>
      (((project volume hs).continuous.comp (observe_continuous hv hq κ u)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const
      (show ‖w‖ < ‖w‖+1 by linarith)] with u hu
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((restrict_norm hs _).trans
      ((observe_bound hv hq κ t u).trans hu.le)) 2
  · exact Eventually.of_forall (fun t => (((project volume hs).continuous.comp
      (observe hv hq κ t).continuous).norm.pow 2).tendsto w)

theorem joint_rectangle (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (w : H)
    (ha : MeasurableSet A) (hs : MeasurableSet S) :
    ‖project (logProduct ν) (ha.prod hs) (joint ν hv hq κ w)‖^2 =
      ∫ t in A, ‖project volume hs (observe hv hq κ t w)‖^2 ∂ν := by
  refine (position_dense hv (U_c1 κ q) κ).induction_on w ?_ ?_
  · exact isClosed_eq (((project (logProduct ν) (ha.prod hs)).continuous.comp
      (joint ν hv hq κ).continuous).norm.pow 2) (marginal_continuous ν hv hq κ A hs)
  · exact fun f => joint_rectangle_core ν hv hq f ha hs

theorem joint_norm (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (w : H) :
    ‖joint ν hv hq κ w‖^2 = ∫ t, ‖observe hv hq κ t w‖^2 ∂ν := by
  simpa only [Set.univ_prod_univ,project_all,setIntegral_univ] using
    joint_rectangle ν hv hq κ w MeasurableSet.univ MeasurableSet.univ

theorem joint_injective (hv : v ≠ 0) (hq : 0 ≤ q) (hk : κ ≠ 0) :
    Function.Injective (joint ν hv hq κ) := by
  intro w u he
  have hz : ∫ t, ‖observe hv hq κ t (w-u)‖^2 ∂ν = 0 := by
    rw [← joint_norm,map_sub,he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨t,ht⟩ := ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (slice_integrable ν hv hq κ _)).mp hz).exists
  apply observe_injective hv hq hk t
  change ‖observe hv hq κ t (w-u)‖^2 = 0 at ht
  rw [map_sub,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at ht
  exact ht

theorem joint_born (hv : v ≠ 0) (hq : 0 ≤ q) (hk : κ ≠ 0) {w : H} (hw : w ≠ 0)
    (ha : MeasurableSet A) (hs : MeasurableSet S) :
    (⟪w,effect (joint ν hv hq κ) (ha.prod hs) w⟫_ℂ).re =
      ∫ s in A, conditional (observe hv hq κ s) w hs * ‖observe hv hq κ s w‖^2 ∂ν := by
  rw [born,Complex.ofReal_re,joint_rectangle ν hv hq κ _ ha hs]
  apply integral_congr_ae
  refine ae_of_all _ (fun s => ?_)
  dsimp only
  have hp := success_pos _ (observe_injective hv hq hk s) hw
  rw [success,Complex.ofReal_re] at hp
  rw [conditional,born,success,Complex.ofReal_re,Complex.ofReal_re,div_mul_cancel₀ _ hp.ne']

theorem joint_shape (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    {Ψ : Field} (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    (ha : MeasurableSet A) (hs : MeasurableSet S) :
    (⟪prepared hv κ q hg sg,effect (joint ν hv hq κ) (ha.prod hs)
      (prepared hv κ q hg sg)⟫_ℂ).re =
      ∫ s in A, (Read.position (slice Ψ (Real.exp s))).real S *
        ‖observe hv hq κ s (prepared hv κ q hg sg)‖^2 ∂ν := by
  rw [born,Complex.ofReal_re,joint_rectangle ν hv hq κ _ ha hs]
  apply integral_congr_ae
  refine ae_of_all _ (fun s => ?_)
  dsimp only
  have h := born_position hv hq hg sg hne hp hi (Real.exp_pos s) hs
  have hd := observed_mass hv hq hg sg hp hi (Real.exp_pos s) MeasurableSet.univ
  rw [Real.log_exp,conditional,born,success,Complex.ofReal_re,Complex.ofReal_re] at h
  rw [Real.log_exp,success,Complex.ofReal_re,setIntegral_univ] at hd
  obtain ⟨hc,hc'⟩ := slice_regular hv hg sg hp hi (Real.exp_pos s)
  have m := mass_pos hc hc' (slice_edge hv hg (RightEdge.of_compact sg hne) hp hi (Real.exp_pos s))
  rw [← h,div_mul_cancel₀]
  rw [hd]
  exact mul_ne_zero (pow_ne_zero 2 (adjust_pos _ _).ne') m.ne'

#print axioms marginal_continuous
#print axioms joint_rectangle
#print axioms joint_norm
#print axioms joint_injective
#print axioms joint_born
#print axioms joint_shape
end ADM.Cone.Volume
