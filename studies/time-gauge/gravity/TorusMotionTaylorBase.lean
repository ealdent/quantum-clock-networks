import TorusMotionIdentitySlope
import TorusMotionFields

/-! # Uniform Taylor remainders with a common displacement

Two applications of the real mean value inequality give a Lipschitz
constant in the two base points and keep both powers of the displacement.
-/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set TorusSpace
open scoped Topology ContDiff
open TorusAtlas (Atlas)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 680000

def remainder {s c : ℝ} (u : Atlas s c) (d : Input) :=
  avg (restK (u.core d) (u.core (low d)) (waveQ d) (u.P (low d)))

namespace Taylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gap (F : E → ℝ) (a h : E) :=
  F (a + h) - F a - fderiv ℝ F a h

private theorem step {F : E → ℝ} {a b h : E} {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ t, ‖t‖ ≤ ‖h‖ → ContDiffAt ℝ 3 F (a+t))
    (hb : ∀ t, ‖t‖ ≤ ‖h‖ → ContDiffAt ℝ 3 F (b+t))
    (hl : ∀ t, ‖t‖ ≤ ‖h‖ →
      ‖fderiv ℝ (fderiv ℝ F) (a+t) - fderiv ℝ (fderiv ℝ F) (b+t)‖ ≤ K * ‖a-b‖) :
    |gap F a h - gap F b h| ≤ K * ‖a-b‖ * ‖h‖^2 := by
  let S := Metric.closedBall (0:E) ‖h‖
  let g := fun t => F (a+t) - F (b+t)
  let D := fun t => fderiv ℝ F (a+t) - fderiv ℝ F (b+t)
  let D₂ := fun t => fderiv ℝ (fderiv ℝ F) (a+t) - fderiv ℝ (fderiv ℝ F) (b+t)
  have hc : Convex ℝ S := convex_closedBall _ _
  have h0 : (0:E) ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hh : h ∈ S := by simp [S,Metric.mem_closedBall]
  have hn (t : E) (ht : t ∈ S) : ‖t‖ ≤ ‖h‖ := by simpa [S,Metric.mem_closedBall] using ht
  have hd (t : E) (ht : t ∈ S) : HasFDerivWithinAt D (D₂ t) S t := by
    have h₁ := ((ha t (hn t ht)).fderiv_right (m:=2) (by norm_num)).differentiableAt (by norm_num)
    have h₂ := ((hb t (hn t ht)).fderiv_right (m:=2) (by norm_num)).differentiableAt (by norm_num)
    exact (((hasFDerivAt_comp_add_left a).mpr h₁.hasFDerivAt).sub
      ((hasFDerivAt_comp_add_left b).mpr h₂.hasFDerivAt)).hasFDerivWithinAt
  have hg (t : E) (ht : t ∈ S) : HasFDerivWithinAt g (D t) S t := by
    have h₁ := (ha t (hn t ht)).differentiableAt (by norm_num)
    have h₂ := (hb t (hn t ht)).differentiableAt (by norm_num)
    exact (((hasFDerivAt_comp_add_left a).mpr h₁.hasFDerivAt).sub
      ((hasFDerivAt_comp_add_left b).mpr h₂.hasFDerivAt)).hasFDerivWithinAt
  have hbnd (t : E) (ht : t ∈ S) : ‖D t - D 0‖ ≤ K * ‖a-b‖ * ‖h‖ := by
    have hv := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (fun v hv => hl v (hn v hv)) h0 ht
    rw [sub_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hn t ht) (by positivity))
  have he := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hg hbnd h0 hh
  simp only [g,D,sub_zero,add_zero,ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at he
  rw [sq,← mul_assoc]
  refine le_trans (le_of_eq ?_) he
  unfold gap
  congr 1
  ring

theorem gap_lip {F : E → ℝ} {z : E} (hf : ContDiffAt ℝ 3 F z) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ a b h : E,
      ‖a-z‖ < r → ‖b-z‖ < r → ‖h‖ < r →
      |gap F a h - gap F b h| ≤ K * ‖a-b‖ * ‖h‖^2 := by
  have h₁ := hf.fderiv_right (m:=2) (by norm_num)
  have h₂ := h₁.fderiv_right (m:=1) (by norm_num)
  obtain ⟨K,U,hU,hK⟩ := h₂.exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hf.eventually (by simp)))
  refine ⟨K+1,r/2,by positivity,by positivity,?_⟩
  intro a b h ha hb' hh
  have sub (w : E) (hw : ‖w-z‖ < r/2) (t : E) (ht : ‖t‖ ≤ ‖h‖) :
      w+t ∈ U ∧ ContDiffAt ℝ 3 F (w+t) := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,show w+t-z=w-z+t by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine step (by positivity) (fun t ht => (sub _ ha t ht).2)
    (fun t ht => (sub _ hb' t ht).2) ?_
  intro t ht
  have he := hK.dist_le_mul _ (sub _ ha t ht).1 _ (sub _ hb' t ht).1
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))

#print axioms gap_lip
end Taylor
end ADM.Quantum.Motion
