import GowdyVolumeUVFlow

/-! # Zero transition amplitude to every fixed packet in the raw limit -/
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

open VolumeFlow (left right)
open ArealWindow (event_ae event_inner)
open Set

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem half_lines (c : ℝ) (y : Kin E) : left c y + right c y = y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (left c y) (right c y),
    event_ae (measurableSet_Iic (a := c)) y, event_ae (measurableSet_Ioi (a := c)) y]
    with k hk hl hr
  rw [hk,Pi.add_apply,left,right,hl,hr]
  by_cases h : k ≤ c
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem detector_bound (c : ℝ) (y x : Kin E) :
    ‖⟪y,x⟫_ℂ‖ ≤ ‖y‖ * ‖left c x‖ + ‖right c y‖ * ‖x‖ := by
  have he : ⟪y,x⟫_ℂ = ⟪y,left c x⟫_ℂ + ⟪right c y,x⟫_ℂ := by
    rw [left,← event_inner,← inner_add_left,← show left c y =
      ArealWindow.event (measurableSet_Iic (a := c)) y from rfl,half_lines]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

end

/-- Any fixed test vector loses all overlap. Multiplication by an
arbitrary cutoff-dependent global phase cannot fix this failure. -/
theorem escape_overlap {a b : ℝ} (hab : a < b) (r : ℝ → ℝ) (x y : State) :
    Tendsto (fun J => ‖⟪y,raw r J a b x⟫_ℂ‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : (0:ℝ) < ε/2 := half_pos hε
  have hr := (VolumeFlow.right_tail 0 (fourier y)).mul_const ‖x‖
  rw [zero_mul] at hr
  obtain ⟨t,ht⟩ := (hr.eventually (gt_mem_nhds he)).exists
  let c := 0 + 3/4*t
  have hl := (Real.continuous_sqrt.tendsto _).comp (escape hab r x c)
  have h := hl.const_mul ‖y‖
  rw [Real.sqrt_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he)] with J hJ
  change ‖y‖ * Real.sqrt (‖left c (fourier (raw r J a b x))‖^2) < ε/2 at hJ
  rw [Real.sqrt_sq (norm_nonneg _)] at hJ
  change ‖right c (fourier y)‖ * ‖x‖ < ε/2 at ht
  rw [Real.dist_eq,sub_zero,abs_norm,← fourier.inner_map_map y]
  apply (detector_bound c _ _).trans_lt
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  linarith only [ht,hJ]

#print axioms half_lines
#print axioms detector_bound
#print axioms escape_overlap

end ADM.Gowdy.VolumeUV
