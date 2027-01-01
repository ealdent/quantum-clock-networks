import TorusMotionFlowBase

/-! # An exact observation segment and a smooth extension for the comparison cost -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

/-- Only the reference shear has to stay in the inner quarter. The state
being compared may reach either clip. -/
structure Segment (u : Atlas s c) (a T ε : ℝ) (γ : ℝ → TorusAtlas.State) : Prop where
  solution : Trajectory u (γ 0) ε γ
  start : (γ 0).1 = s
  time : 0 ≤ T
  interval : T ≤ a
  margin : T < ε
  small : ∀ t, |t| ≤ T → ‖(γ t).2‖ ≤ a/4

theorem segment_of_trajectory (h : Trajectory u d₀ ε γ) (hs : d₀.1 = s)
    (ht : 0 ≤ T) (ha : T ≤ a) (he : T < ε)
    (hb : ∀ t, |t| ≤ T → ‖(γ t).2‖ ≤ a/4) : Segment u a T ε γ :=
  ⟨by rwa [h.initial],by rwa [h.initial],ht,ha,he,hb⟩

theorem positive_segment (h : Trajectory u d₀ ε γ) (hs : d₀.1 = s)
    (hb : ‖d₀.2‖ < a/4) : ∃ T > 0, Segment u a T ε γ := by
  have hc := (h.ode 0 h.start).continuousAt.snd.norm
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
    (hc.preimage_mem_nhds (gt_mem_nhds (show ‖(γ 0).2‖ < a/4 by rwa [h.initial])))
  have ha : 0 < a := by linarith [norm_nonneg d₀.2]
  let T := min a (min (ε/2) (δ/2))
  have hT : 0 < T := lt_min ha (lt_min (half_pos h.pos) (half_pos hδ))
  have he : T < ε := (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self h.pos)
  have ht : T < δ := (min_le_of_right_le (min_le_right _ _)).trans_lt (half_lt_self hδ)
  refine ⟨T,hT,segment_of_trajectory h hs hT.le (min_le_left _ _) he (fun t h₁ => ?_)⟩
  exact le_of_lt (hu (show t ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]; exact h₁.trans_lt ht))

/-- This time argument is the identity around the entire closed
observation interval. Its values lie inside the trajectory's open domain. -/
private def cutTime (T ε t : ℝ) : ℝ :=
  t * Real.smoothTransition ((ε^2-t^2)/(ε^2-((T+ε)/2)^2))

def extendPath (T ε : ℝ) (γ : ℝ → TorusAtlas.State) := γ ∘ cutTime T ε

namespace Segment
variable (h : Segment u a T ε γ)
include h

theorem in_time (ht : |t| ≤ T) : t ∈ Ioo (-ε) ε :=
  abs_lt.mp (ht.trans_lt h.margin)

theorem scale (ht : |t| ≤ T) : (γ t).1 = s+t :=
  (h.solution.time (h.in_time ht)).trans (by rw [h.start])

theorem pure (ht : |t| ≤ T) : TorusAtlas.Homogeneous.Pure (γ t) :=
  h.solution.pure t (h.in_time ht)

theorem in_domain (ht : |t| ≤ T) : γ t ∈ domain s a := by
  have hb := (h.small t ht).trans (show a/4 ≤ a by linarith [h.time,h.interval])
  simp only [Prod.norm_def,max_le_iff] at hb
  exact domain_iff.mpr ⟨by rw [h.scale ht,add_sub_cancel_left]; exact ht.trans h.interval,hb⟩

private theorem cut_pos : 0 < ε^2-((T+ε)/2)^2 := by
  have hm := h.margin
  have hp := h.time
  nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < T+3*ε by linarith)]

private theorem cut_inside (t : ℝ) : cutTime T ε t ∈ Ioo (-ε) ε := by
  apply abs_lt.mp
  unfold cutTime
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases ht : |t| < ε
  · exact (mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)).trans_lt ht
  have hs := pow_le_pow_left₀ h.solution.pos.le (le_of_not_gt ht) 2
  rw [sq_abs] at hs
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h.cut_pos.le),mul_zero]
  exact h.solution.pos

theorem extension : ContDiff ℝ 2 (extendPath T ε γ) := by
  have hc : ContDiff ℝ 2 (cutTime T ε) :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact ((h.solution.smooth.contDiffAt (isOpen_Ioo.mem_nhds (h.cut_inside x))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp x hc.contDiffAt

theorem agrees (ht : |t| ≤ T) : extendPath T ε γ =ᶠ[𝓝 t] γ := by
  have hb : |t| < (T+ε)/2 := by linarith [h.margin]
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hb)] with r hr
  have hz := pow_le_pow_left₀ (abs_nonneg r) hr.le 2
  rw [sq_abs] at hz
  simp only [extendPath,Function.comp_apply,cutTime,Real.smoothTransition.one_of_one_le
    ((one_le_div h.cut_pos).mpr (sub_le_sub_left hz _)),mul_one]

theorem ext_rate (ht : |t| ≤ T) :
    HasDerivAt (extendPath T ε γ) (TorusAtlas.Homogeneous.field u (γ t)) t :=
  (h.solution.ode t (h.in_time ht)).congr_of_eventuallyEq (h.agrees ht)

#print axioms extension
#print axioms ext_rate
end Segment

#print axioms positive_segment

end ADM.Quantum.Motion
