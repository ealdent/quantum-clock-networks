import SchwarzschildFrame
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The smooth Schwarzschild factor as a function of the embedding

At fixed positive mass, the physical branch is the unique positive solution
of (ρ − 1) exp ρ = −U V. The inverse remains smooth at both horizons.
-/

noncomputable section
namespace Schwarzschild.NullMetric
open Filter Frame
open scoped Topology ContDiff

def chart (r : ℝ) := (r - 1) * Real.exp r

theorem chart_smooth : ContDiff ℝ ∞ chart := by unfold chart; fun_prop

theorem chart_deriv (r : ℝ) : HasDerivAt chart (r * Real.exp r) r := by
  refine (((hasDerivAt_id' r).sub_const 1).fun_mul (Real.hasDerivAt_exp r)).congr_deriv ?_
  ring

theorem increasing : StrictMonoOn chart (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) chart_smooth.continuous.continuousOn ?_
  rw [interior_Ici]
  intro r hr
  rw [(chart_deriv r).deriv]
  exact mul_pos hr (Real.exp_pos r)

theorem chart_range {y : ℝ} (hy : -1 < y) : ∃ r : ℝ, 0 < r ∧ chart r = y := by
  have h0 : chart 0 < y := by simpa [chart] using hy
  have hi : y ≤ chart (1 + |y|) := by
    unfold chart
    rw [add_sub_cancel_left]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp_iff.mpr (by positivity)))
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 + |y| by positivity)
    chart_smooth.continuous.continuousOn ⟨h0.le, hi⟩
  exact ⟨r, hr.1.lt_of_ne (fun er => h0.ne (er ▸ e)), e⟩

def radius (y : ℝ) := if h : -1 < y then (chart_range h).choose else 0

theorem radius_spec {y : ℝ} (h : -1 < y) : 0 < radius y ∧ chart (radius y) = y := by
  rw [radius, dif_pos h]
  exact (chart_range h).choose_spec

theorem radius_chart {r : ℝ} (h : 0 < r) : radius (chart r) = r := by
  have h0 : -1 < chart r := by
    simpa [chart] using increasing (Set.left_mem_Ici : (0 : ℝ) ∈ Set.Ici 0) h.le h
  exact increasing.injOn (radius_spec h0).1.le h.le (radius_spec h0).2

theorem radius_smooth {y : ℝ} (h : -1 < y) : ContDiffAt ℝ ∞ radius y := by
  obtain ⟨r, hr, rfl⟩ := chart_range h
  have df := (chart_deriv r).hasFDerivAt_equiv (mul_ne_zero hr.ne' (Real.exp_ne_zero _))
  have c := chart_smooth.contDiffAt (x := r)
  have top : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have s := c.hasStrictFDerivAt' df top
  have e := s.localInverse_apply_image
  have inv : ContDiffAt ℝ ∞ (s.localInverse chart _ r) (chart r) := by
    refine (s.toOpenPartialHomeomorph chart).contDiffAt_symm_deriv
      (mul_ne_zero hr.ne' (Real.exp_ne_zero r)) s.image_mem_toOpenPartialHomeomorph_target ?_ ?_
    · change HasDerivAt chart (r * Real.exp r) (s.localInverse chart _ r (chart r))
      rw [e]
      exact chart_deriv r
    · exact chart_smooth.contDiffAt
  refine inv.congr_of_eventuallyEq (s.localInverse_unique ?_)
  filter_upwards [lt_mem_nhds hr] with t ht using radius_chart ht

/-- The conformal factor in −w dU dV, with argument z = U V. -/
def w (m z : ℝ) := Kruskal.omega m (radius (-z))

theorem w_pos {m z : ℝ} (hm : 0 < m) (hz : z < 1) : 0 < w m z := by
  have hr := (radius_spec (neg_lt_neg hz)).1
  unfold w Kruskal.omega
  positivity

theorem w_smooth (m : ℝ) {z : ℝ} (hz : z < 1) : ContDiffAt ℝ ∞ (w m) z := by
  have h : ContDiffAt ℝ ∞ (fun x => radius (-x)) z :=
    (radius_smooth (neg_lt_neg hz)).comp z contDiffAt_id.neg
  exact contDiffAt_const.div (h.mul h.exp)
    (mul_ne_zero (radius_spec (neg_lt_neg hz)).1.ne' (Real.exp_ne_zero _))

/-- Differentiating the inverse on its physical branch reproduces the
gradient used in the ADM comparison, including U V = 0. -/
theorem w_deriv (m : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (w m) (-chart r) = gradient m r := by
  have inRange : -chart r < 1 := by
    have h := increasing (Set.left_mem_Ici : (0 : ℝ) ∈ Set.Ici 0) hr.le hr
    simp only [chart, Real.exp_zero] at *
    linarith
  have left := ((w_smooth m inRange).differentiableAt (by simp)).hasDerivAt.comp r
    (chart_deriv r).fun_neg
  have right := omega_derivative m (chart_deriv r).fun_neg
    (hasDerivAt_const r (1 : ℝ)) (hasDerivAt_id' r) hr (fun t => by simp [chart])
  have eq : (w m ∘ fun t => -chart t) =ᶠ[𝓝 r] (fun t => Kruskal.omega m t) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    simp [w, radius_chart ht]
  have e := left.unique (right.congr_of_eventuallyEq eq)
  rw [mul_one, mul_zero, add_zero] at e
  exact mul_right_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hr.ne' (Real.exp_ne_zero _))) e

#print axioms radius_spec
#print axioms radius_smooth
#print axioms w_smooth
#print axioms w_deriv
end Schwarzschild.NullMetric
