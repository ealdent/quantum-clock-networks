import TorusMotionKineticBase

/-! # Uniform control before reintroducing the inverse volume -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce hess)
open TorusLapse (Cap)
open Real (sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c C K δ η m y : ℝ} {u : Atlas s c} {d e : Input}

namespace Kinetic

def sizePrice (C : ℝ) := 263251 * C^2

theorem sizePrice_nonneg (C : ℝ) : 0 ≤ sizePrice C := by
  unfold sizePrice
  positivity

theorem Base.raw_size (h : Base u d K) (hk : 1 ≤ K) (hc : 36*K ≤ C) (hη : 0 < η) :
    M (waveP u d) ≤ C * (waveSize d + η) :=
  h.strong.trans (mul_le_mul (by linarith only [hk,hc])
    (le_add_of_nonneg_right hη.le) (size_pos d) (by linarith only [hk,hc]))

theorem Base.bare_bound (h : Base u d K) (hk : 1 ≤ K) (hc : 36*K ≤ C) :
    |bare u d| ≤ sizePrice C * sqrt (excess u d) * waveSize d := by
  suffices ∀ η : ℝ, 0 < η → |bare u d| ≤
      sizePrice C * (sqrt (excess u d)+η) * (waveSize d+η) by
    simpa only [add_zero] using absorb_zero_limit
      (F:=fun y => sizePrice C * (sqrt (excess u d)+y) * (waveSize d+y)) (by fun_prop) this
  intro η hη
  obtain ⟨f,hf,hu,hg⟩ := h.choose hk hc hη
  let m := waveSize d + η
  let y := sqrt (excess u d) + η
  let U := reduce (g (u.core (low d))).b (waveP u d) f
  have hm : 0 ≤ m := add_nonneg (size_pos d) hη.le
  have hy : 0 ≤ y := add_nonneg (Real.sqrt_nonneg _) hη.le
  have hc₁ : 1 ≤ C := by linarith only [hk,hc]
  have hc₀ : 0 ≤ C := by linarith only [hc₁]
  have hcrud : M U ≤ 325*C*m := by
    have hr : M U ≤ M (waveP u d) + 324 * M (hess f) := gauge_reduce_bound h.cap _ _
    change M (hess f) ≤ C*m at hf
    have hb : M (waveP u d) ≤ C*m := h.raw_size hk hc hη
    linarith only [hr,hf,hb]
  have hv : W (divT chart (waveP u d)) ≤ C*m :=
    h.div.trans ((le_add_of_nonneg_right hη.le).trans (le_mul_of_one_le_left hm hc₁))
  have hq := gauge_entry (m:=1/256000) (by norm_num) h.cap
  rw [bare,gauge_kin (low_q_const h.ball) (waveP u d) f]
  refine (abs_add_le _ _).trans ((add_le_add (gauge_kin_bound hq U U)
    (W_cs (divT chart (waveP u d)) (grad chart f))).trans ?_)
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 810))
    hcrud (M_nonneg U) (by positivity)
  have hz := mul_le_mul hv hg (W_nonneg _) (mul_nonneg hc₀ hm)
  refine (add_le_add hx hz).trans_eq ?_
  unfold sizePrice m
  ring

/-- Input at d, comparison at e. No corrector equation is imposed at e. -/
structure Step (u : Atlas s c) (e d : Input) (K C : ℝ) : Prop where
  start : Base u d K
  finish : Base u e K
  q : ∀ x, Cap x ((g (u.core (low e))).q - (g (u.core (low d))).q) (C*‖e-d‖)
  w : |weight u e - weight u d| ≤ C*‖e-d‖
  momentum : M (waveP u e - waveP u d) ≤ C * ‖e-d‖ * waveSize d
  div : W (divT chart (waveP u e - waveP u d)) ≤ C * ‖e-d‖ * waveSize d

theorem Step.bare_diff (h : Step u e d K C) (hk : 1 ≤ K) (hc : 36*K ≤ C) :
    |bare u e - bare u d| ≤ gaugePrice C * ‖e-d‖ * waveSize d *
      (sqrt (excess u d) + ‖e-d‖ * waveSize d) := by
  let F := fun η : ℝ => gaugePrice C * ‖e-d‖ * (waveSize d+η) *
    ((sqrt (excess u d)+η) + ‖e-d‖ * (waveSize d+η))
  suffices ∀ η : ℝ, 0 < η → |bare u e - bare u d| ≤ F η by
    simpa only [F,add_zero] using absorb_zero_limit (F:=F) (by unfold F; fun_prop) this
  intro η hη
  obtain ⟨f,hf,hu,hg⟩ := h.start.choose hk hc hη
  have hc₀ : 0 ≤ C := by linarith only [hk,hc]
  have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a:=waveSize d) hη.le)
    (mul_nonneg hc₀ (norm_nonneg (e-d)))
  exact gauge_kin_uniform (low_q_const h.start.ball) (low_q_const h.finish.ball)
    h.start.cap h.finish.cap hc₀ (norm_nonneg (e-d))
    (add_nonneg (size_pos d) hη.le) (add_nonneg (Real.sqrt_nonneg (excess u d)) hη.le)
    h.q (h.start.raw_size hk hc hη) (h.momentum.trans hh) (h.div.trans hh) hf hu hg

#print axioms Base.bare_bound
#print axioms Step.bare_diff
end Kinetic
end ADM.Quantum.Motion
