import SplitBoostCoords
import SplitPaths

/-! # Smooth coordinate action and continuity of Gaussian variance -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

open Moment (variance)

/-- The time and space variables enter the actual torus lift jointly smoothly. -/
theorem move_joint : ContDiff ℝ ∞ (fun p : ℝ × Point => move (u p.1) 0 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Point => u p.1) := u_smooth.comp contDiff_fst
  have k (i : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × Point => p.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Point => tilt (u p.1) (p.2 0)) :=
    (h.mul (k 0).sin).div (contDiff_const.add (h.mul (k 0).cos))
      fun p => (lower_pos (valid p.1) _).ne'
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [move_first,angle,zero_add,sub_zero,boost]
    exact (k 0).sub (contDiff_const.mul (contDiff_arctan.comp ht))
  simp only [move,if_neg hi]
  exact k i

theorem σ_joint (f : R) : ContDiff ℝ ∞ (fun p : ℝ × Point => eval p.2 ((coords p.1).σ f)) :=
  (smooth f).comp move_joint

theorem b_joint : ContDiff ℝ ∞ (fun p : ℝ × Point => eval p.2 (coords p.1).b) := by
  simp only [b_eval,B]
  exact (contDiff_cosh.comp contDiff_fst).add
    ((contDiff_sinh.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).cos)

theorem lapse_joint (f : R) :
    ContDiff ℝ ∞ (fun p : ℝ × Point => eval p.2 ((coords p.1).lapse f)) := by
  simp only [Coordinates.lapse,map_mul,map_pow]
  exact (b_joint.pow 5).mul (σ_joint f)

/-- Joint pointwise continuity suffices for the Gaussian variance on the compact torus. -/
theorem variance_joint {X : Type} [TopologicalSpace X] (g : X → R)
    (hg : Continuous (fun p : X × Point => eval p.2 (g p.1))) :
    Continuous (fun t => variance (g t)) := by
  unfold variance
  apply continuous_const.mul
  apply continuous_avg (fun t => g t * g t)
  simp only [map_mul]
  exact hg.mul hg

theorem variance_weighted (p f : R) (r : ℝ) :
    Tendsto (fun t => variance (p * (coords t).lapse f - p * (coords r).lapse f)) (𝓝 r) (𝓝 0) := by
  have h := variance_joint (fun t => p * (coords t).lapse f - p * (coords r).lapse f)
    (by
      simp only [map_sub,map_mul]
      have hp := (smooth p).continuous.comp (show Continuous (fun q : ℝ × Point => q.2) from continuous_snd)
      have hr := (smooth ((coords r).lapse f)).continuous.comp (show Continuous (fun q : ℝ × Point => q.2) from continuous_snd)
      exact (hp.mul (lapse_joint f).continuous).sub (hp.mul hr))
  simpa only [sub_self,variance,zero_mul,map_zero,mul_zero] using h.tendsto r

theorem variance_continuous (f : R) (r : ℝ) :
    Tendsto (fun t => variance ((coords t).lapse f - (coords r).lapse f)) (𝓝 r) (𝓝 0) := by
  simpa only [one_mul] using variance_weighted 1 f r

#print axioms move_joint
#print axioms σ_joint
#print axioms b_joint
#print axioms lapse_joint
#print axioms variance_joint
#print axioms variance_weighted
#print axioms variance_continuous

end ADM.Split.Finite.GNS.Boost
