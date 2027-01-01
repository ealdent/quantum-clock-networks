import Charts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/- Smooth functions that are one near a point and zero away from it. The proof that `exp (-1/x)` is smooth at zero follows Mathlib's `SmoothTransition`. -/
namespace Bump
open Polynomial Set Filter Charts
open scoped Topology ContDiff

/-- `exp (-1/x)` for `x > 0`, and zero otherwise. -/
noncomputable def flat (x : ℝ) : ℝ := if x ≤ 0 then 0 else Real.exp (-x⁻¹)

theorem flat_zero {x : ℝ} (h : x ≤ 0) : flat x = 0 := if_pos h

theorem flat_pos {x : ℝ} (h : 0 < x) : 0 < flat x := by unfold flat; rw [if_neg h.not_ge]; exact Real.exp_pos _

theorem flat_nonneg (x : ℝ) : 0 ≤ flat x := by
  rcases le_or_gt x 0 with h | h
  · rw [flat_zero h]
  · exact (flat_pos h).le

theorem poly_exp (p : ℝ[X]) : Tendsto (fun x => p.eval x / Real.exp x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have := (tendsto_const_nhds (x := c)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    rw [eval_monomial, Real.exp_neg]; ring
  | add p q hp hq =>
    have := hp.add hq
    rw [add_zero] at this
    refine this.congr fun x => ?_
    rw [eval_add]; ring

theorem poly_flat (p : ℝ[X]) : Tendsto (fun x => p.eval x⁻¹ * flat x) (𝓝 0) (𝓝 0) := by
  simp only [flat, mul_ite, mul_zero]
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  have : Tendsto (fun x => p.eval x⁻¹ / Real.exp x⁻¹) (𝓝[>] 0) (𝓝 0) := (poly_exp p).comp tendsto_inv_nhdsGT_zero
  refine this.congr' (mem_of_superset self_mem_nhdsWithin fun x _ => ?_)
  show _ / _ = _ * _
  rw [Real.exp_neg]; rfl

theorem deriv_flat (p : ℝ[X]) (x : ℝ) : HasDerivAt (fun x => p.eval x⁻¹ * flat x) ((X ^ 2 * (p - derivative (R := ℝ) p)).eval x⁻¹ * flat x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [flat_zero h.le, mul_zero]
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [flat_zero hy.le, mul_zero]
  · rw [flat_zero le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((poly_flat (p * X)).mono_left inf_le_left).congr fun x => ?_
    rw [slope_def_field, flat_zero le_rfl, eval_mul, eval_X]; ring
  · have := ((p.hasDerivAt x⁻¹).mul (hasDerivAt_neg _).exp).comp x (hasDerivAt_inv h.ne')
    convert this.congr_of_eventuallyEq _ using 1
    · unfold flat
      rw [if_neg h.not_ge]
      simp only [eval_mul, eval_pow, eval_X, eval_sub]
      ring
    · filter_upwards [lt_mem_nhds h] with y hy
      unfold flat
      rw [if_neg hy.not_ge]; rfl

theorem flat_smooth {m : ℕ∞} : ContDiff ℝ m flat := by
  have all : ∀ (k : ℕ) (p : ℝ[X]), ContDiff ℝ k fun x => p.eval x⁻¹ * flat x := by
    intro k
    induction k with
    | zero => exact fun p => contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (deriv_flat p x).continuousAt)
    | succ k h =>
      intro p
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = k + 1 from rfl]
      refine contDiff_succ_iff_deriv.2 ⟨fun x => (deriv_flat p x).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun x => p.eval x⁻¹ * flat x) = _ from funext fun x => (deriv_flat p x).deriv]
      exact h _
  have := contDiff_all_iff_nat.2 (fun k => all k 1) m
  simpa only [eval_one, one_mul] using this

/-- A smooth step from zero to one. -/
noncomputable def step (x : ℝ) : ℝ := flat x / (flat x + flat (1 - x))

theorem step_den (x : ℝ) : 0 < flat x + flat (1 - x) := by
  rcases le_or_gt x 0 with h | h
  · exact add_pos_of_nonneg_of_pos (flat_nonneg _) (flat_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (flat_pos h) (flat_nonneg _)

theorem step_smooth {m : ℕ∞} : ContDiff ℝ m step := flat_smooth.div (flat_smooth.add (flat_smooth.comp (contDiff_const.sub contDiff_id))) fun x => (step_den x).ne'

theorem step_zero {x : ℝ} (h : x ≤ 0) : step x = 0 := by unfold step; rw [flat_zero h, zero_div]

theorem step_one {x : ℝ} (h : 1 ≤ x) : step x = 1 := by
  have := step_den x
  unfold step
  rw [flat_zero (show 1 - x ≤ 0 by linarith), add_zero] at *
  exact div_self this.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **There are smooth functions that are one near a point and zero outside a small compact piece around it.** -/
theorem exists_bump (p : E) {O : Set E} (hO : O ∈ 𝓝 p) : ∃ (u : E → ℝ) (K : Set E), (∀ m : ℕ∞, ContDiff ℝ m u) ∧ IsCompact K ∧ K ⊆ O ∧ (∀ y ∉ K, u y = 0) ∧ ∀ᶠ y in 𝓝 p, u y = 1 := by
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hO
  have sq : 0 < ρ ^ 2 := by positivity
  refine ⟨fun y => step (2 - 2 * ‖y - p‖ ^ 2 / ρ ^ 2), Metric.closedBall p ρ, fun m => ?_, isCompact_closedBall p ρ, hρ, fun y hy => step_zero ?_, ?_⟩
  · exact step_smooth.comp (contDiff_const.sub ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _))
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    have : ρ ^ 2 ≤ ‖y - p‖ ^ 2 := pow_le_pow_left₀ ρ0.le hy.le 2
    rw [sub_nonpos, le_div_iff₀ sq]; linarith
  · filter_upwards [Metric.ball_mem_nhds p (half_pos ρ0)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have : ‖y - p‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    refine step_one ?_
    have : 2 * ‖y - p‖ ^ 2 / ρ ^ 2 ≤ 1 := by rw [div_le_one sq]; nlinarith
    linarith

#print axioms flat_smooth
#print axioms exists_bump
end Bump
