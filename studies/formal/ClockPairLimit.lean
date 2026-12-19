import Formal.ClockPairControl

/-!
The order score approaches its ideal maximum for arbitrary growing
families, including varying color counts, at vanishing excess energy
times n squared times log n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

open Filter Topology
open scoped Real

variable {N Q : ℕ → ℕ} (growth : Tendsto N atTop atTop)
include growth
theorem converge {E R : ℕ → ℝ}
    (control : ∀ k, (R k - signal (N k))^2 ≤ 128 * (scale (N k) * E k))
    (small : Tendsto (fun k => orderScale (N k) * E k) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 (2*√2)) := by
  have d := ((scale_limit.comp growth).mul small).const_mul (128:ℝ)
  rw [mul_zero,mul_zero] at d
  have t : Tendsto (fun k => (R k - signal (N k))^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' d (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [growth.eventually (eventually_gt_atTop 1)] with k hk
    have p : 1 < (N k:ℝ) := by exact_mod_cast hk
    have h : orderScale (N k) ≠ 0 :=
      (mul_pos (pow_pos (zero_lt_one.trans p) 2) (Real.log_pos p)).ne'
    exact (control k).trans_eq (by dsimp only [Function.comp_apply]; field_simp)
  have s := t.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at s
  have a := (tendsto_zero_iff_abs_tendsto_zero (fun k => R k - signal (N k))).mpr s
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using a.add (score_limit.comp growth)

variable [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)] [∀ k, NeZero (Q k)]
variable (e : ∀ k, (N k : ZMod (Q k)) ≠ 0) (S : ∀ k, Split (N k))
    (u : ∀ k, Wave (N k) (Q k)) (p : ∀ k, weight (u k) = 1)
    (small : Tendsto (fun k => orderScale (N k) *
      Wall.energy (fixed (graph (N k))) (u k)) atTop (𝓝 0))
include e p small

theorem stable :
    Tendsto (fun k => reading (S k) (u k)) atTop (𝓝 (2*√2)) :=
  converge growth (fun k => global_estimate (e k) (S k) (u k) (p k)) small

theorem exceeds :
    ∀ᶠ k in atTop, 2 < reading (S k) (u k) := by
  apply (stable growth e S u p small).eventually
  apply lt_mem_nhds
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

end ClockNetwork.Layer
