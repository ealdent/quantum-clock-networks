import TorusMovingControl
import TorusNoetherPropagation

/-! # A smooth moving atlas segment, with no restriction to zero modes -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

/-- The inner quarter is required only on the closed observation interval.
The open time interval supplies the margin for a smooth extension. -/
structure Segment (u : Atlas s c) (a T ε : ℝ) (γ : ℝ → Input) : Prop where
  solution : TorusAtlas.Noether.HamiltonOn u γ (Ioo (-ε) ε)
  smooth : ∀ t ∈ Ioo (-ε) ε, ContDiffAt ℝ ∞ γ t
  scale : ∀ t ∈ Ioo (-ε) ε, (γ t).1 = s+t
  time : 0 ≤ T
  interval : T ≤ a
  margin : T < ε
  small : ∀ t, |t| ≤ T → ‖(γ t).2‖ ≤ a/4

/-- Use the same cutoff as the homogeneous theory. -/
abbrev extendPath (T ε : ℝ) (γ : ℝ → Input) := Motion.extendPath T ε γ

private def clippedTime (T ε t : ℝ) : ℝ :=
  t * Real.smoothTransition ((ε^2-t^2)/(ε^2-((T+ε)/2)^2))

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem in_time (ht : |t| ≤ T) : t ∈ Ioo (-ε) ε :=
  abs_lt.mp (ht.trans_lt q.margin)

theorem scale_at (ht : |t| ≤ T) : (γ t).1 = s+t :=
  q.scale t (q.in_time ht)

theorem in_domain (ht : |t| ≤ T) : γ t ∈ domain s a := by
  have hb := (q.small t ht).trans (show a/4 ≤ a by linarith [q.time,q.interval])
  simp only [Prod.norm_def,max_le_iff] at hb
  exact domain_iff.mpr ⟨by rw [q.scale_at ht,add_sub_cancel_left]; exact ht.trans q.interval,hb⟩

theorem zero : |(0:ℝ)| ≤ T := by simpa using q.time

theorem start : (γ 0).1 = s := by simpa using q.scale_at q.zero

private theorem cut_pos : 0 < ε^2-((T+ε)/2)^2 := by
  have hm := q.margin
  have hp := q.time
  nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < T+3*ε by linarith)]

private theorem cut_inside (t : ℝ) : clippedTime T ε t ∈ Ioo (-ε) ε := by
  have hε : 0 < ε := q.time.trans_lt q.margin
  apply abs_lt.mp
  unfold clippedTime
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases ht : |t| < ε
  · exact (mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)).trans_lt ht
  have hs := pow_le_pow_left₀ hε.le (le_of_not_gt ht) 2
  rw [sq_abs] at hs
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) q.cut_pos.le),mul_zero]
  exact hε

theorem ext_inside (t : ℝ) : Ball s u.t (extendPath T ε γ t) :=
  (q.solution _ (q.cut_inside t)).1

private theorem ext_rate (t : ℝ) :
    TorusAtlas.Homogeneous.Rate u (extendPath T ε γ t) (deriv γ (clippedTime T ε t)) := by
  obtain ⟨_,v,hv,hr⟩ := q.solution _ (q.cut_inside t)
  rw [hv.deriv]
  exact hr

theorem extension : ContDiff ℝ ∞ (extendPath T ε γ) := by
  have hc : ContDiff ℝ ∞ (clippedTime T ε) :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (q.smooth _ (q.cut_inside x)).comp x hc.contDiffAt

theorem agrees (ht : |t| ≤ T) : extendPath T ε γ =ᶠ[𝓝 t] γ := by
  have hb : |t| < (T+ε)/2 := by linarith [q.margin]
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hb)] with r hr
  have hz := pow_le_pow_left₀ (abs_nonneg r) hr.le 2
  rw [sq_abs] at hz
  change γ (clippedTime T ε r) = γ r
  rw [clippedTime,Real.smoothTransition.one_of_one_le
    ((one_le_div q.cut_pos).mpr (sub_le_sub_left hz _)),mul_one]

theorem rate_bound (b : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, |t| ≤ b → ∃ v : Input, ‖v‖ ≤ C ∧
      TorusAtlas.Homogeneous.Rate u (extendPath T ε γ t) v := by
  have hc : ContDiff ℝ ∞ (clippedTime T ε) :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  have h : Continuous (fun t => deriv γ (clippedTime T ε t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd := (q.smooth _ (q.cut_inside t)).fderiv_right (m:=0) (by simp)
    exact (hd.continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))).comp (hc.continuous.continuousAt (x:=t))
  obtain ⟨C,hC⟩ := isCompact_Icc (a:=-b) (b:=b) |>.exists_bound_of_continuousOn h.continuousOn
  exact ⟨|C|,abs_nonneg _,fun t ht =>
    ⟨_,(hC t (abs_le.mp ht)).trans (le_abs_self _),q.ext_rate t⟩⟩

#print axioms ext_inside
#print axioms extension
#print axioms agrees
#print axioms rate_bound

end Segment
end ADM.Quantum.Motion.Moving
