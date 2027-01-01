import TorusMotionTaylorPoint
import TorusMotionJoint
import TorusMotionLocal

/-! # Spatially uniform control of the Taylor base points -/
noncomputable section
namespace ADM.Quantum.Motion.Taylor
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 880000

variable {s c : ℝ}

theorem cap_diff {x : Point} {A B : Tensor R} {C : ℝ} (hc : 0 ≤ C)
    (ha : Cap x (A - B) C) : ‖point x A - point x B‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hc).mpr fun j => ?_
  simpa only [Pi.sub_apply,point,Real.norm_eq_abs,map_sub] using ha i j

theorem data_lip (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s), ∀ x : Point,
      ‖data u p.1 x - data u p.2 x‖ ≤ C * ‖p.1-p.2‖ := by
  obtain ⟨A,ha,hq⟩ := q_lip u
  obtain ⟨B,hb,hp⟩ := P_lip u
  refine ⟨max A B,lt_max_of_lt_left ha,?_⟩
  filter_upwards [hq,hp] with p h₁ h₂ x
  rw [Prod.norm_def]
  exact max_le ((cap_diff (by positivity) (h₁ x)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((cap_diff (by positivity) (h₂ x)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem data_center (u : Atlas s c) (x : Point) : data u (center s) x = origin := by
  rw [data,q_center,P_center]
  apply Prod.ext <;> funext i j
  · by_cases h : i = j <;> simp [point,origin,delta,h]
  · rfl

theorem data_small (u : Atlas s c) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, ‖data u d x - origin‖ < r := by
  obtain ⟨C,_,hL⟩ := data_lip u
  have ht : Tendsto (fun d : Input => C * ‖d-center s‖) (𝓝 (center s)) (𝓝 0) := by
    simpa using (show Continuous (fun d : Input => C * ‖d-center s‖) by fun_prop).tendsto (center s)
  have hp : Tendsto (fun d : Input => (d,center s)) (𝓝 (center s)) (𝓝 (center s,center s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hp.eventually hL,ht.eventually (gt_mem_nhds hr)] with d h h' x
  rw [← data_center u x]
  exact (h x).trans_lt h'

theorem step_small (u : Atlas s c) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, ‖stepWave d x‖ < r := by
  have h := data_small u (show 0 < r/2 by positivity)
  filter_upwards [h,(low_tendsto s).eventually h,u.near] with d hd he hb x
  have hg := norm_sub_le (data u d x - origin) (data u (low d) x - origin)
  rw [sub_sub_sub_cancel_right] at hg
  have h' : ‖data u d x - data u (low d) x‖ < r :=
    hg.trans_lt (by have := hd x; have := he x; linarith)
  have hy := (norm_fst_le _).trans_lt h'
  simpa only [data,Prod.fst_sub,split_metric hb,point_add,add_sub_cancel_left,
    stepWave,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using hy

#print axioms cap_diff
#print axioms data_lip
#print axioms data_center
#print axioms data_small
#print axioms step_small
end ADM.Quantum.Motion.Taylor
