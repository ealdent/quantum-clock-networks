import Packet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/- A smooth cutoff at large amplitudes of the waves. The construction is the
   usual one with exp (-1/t), as in Mathlib. -/
namespace Cutoff
open Filter Topology Polynomial Packet
open scoped ContDiff

/-- Zero up to t = 0, and then exp (-1/t). -/
noncomputable def flat (t : ℝ) : ℝ := if t ≤ 0 then 0 else Real.exp (-t⁻¹)

theorem flat_zero {t : ℝ} (h : t ≤ 0) : flat t = 0 := if_pos h
theorem flat_pos {t : ℝ} (h : 0 < t) : 0 < flat t := by rw [flat, if_neg (not_le.mpr h)]; exact Real.exp_pos _
theorem flat_nonneg (t : ℝ) : 0 ≤ flat t := (le_or_gt t 0).elim (fun h => (flat_zero h).ge) fun h => (flat_pos h).le

/-- It dies out at zero faster than any power of 1/t grows. -/
theorem flat_dies (p : ℝ[X]) : Tendsto (fun t => p.eval t⁻¹ * flat t) (𝓝 0) (𝓝 0) := by
  have top : Tendsto (fun t => p.eval t * Real.exp (-t)) atTop (𝓝 0) := by
    induction p using Polynomial.induction_on' with
    | monomial n c => simpa [mul_assoc] using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    | add p q hp hq => simpa [add_mul] using hp.add hq
  have right : Tendsto (fun t => p.eval t⁻¹ * flat t) (𝓝[>] 0) (𝓝 0) := (top.comp tendsto_inv_nhdsGT_zero).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp, flat, if_neg (not_le.mpr ht)])
  have left : Tendsto (fun t => p.eval t⁻¹ * flat t) (𝓝[≤] 0) (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [flat_zero ht, mul_zero])
  have := left.sup right
  rwa [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ] at this

theorem flat_deriv (p : ℝ[X]) (t : ℝ) : HasDerivAt (fun t => p.eval t⁻¹ * flat t) ((X ^ 2 * (p - derivative p)).eval t⁻¹ * flat t) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [flat_zero h.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds h] with y hy
      rw [flat_zero hy.le, mul_zero])
  · rw [flat_zero le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((flat_dies (p * X)).mono_left inf_le_left).congr fun t => ?_
    simp [slope_def_field, flat_zero le_rfl, div_eq_mul_inv, mul_right_comm]
  · have d := ((p.hasDerivAt t⁻¹).mul (hasDerivAt_neg t⁻¹).exp).comp t (hasDerivAt_inv h.ne')
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [flat, not_le.mpr hy]
    · simp [flat, not_le.mpr h]; ring

theorem flat_smooth : ContDiff ℝ ∞ flat := by
  have all : ∀ (m : ℕ) (p : ℝ[X]), ContDiff ℝ m fun t => p.eval t⁻¹ * flat t := fun m => by
    induction m with
    | zero => exact fun p => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (flat_deriv p t).continuousAt)
    | succ m ih =>
        intro p
        rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
        refine contDiff_succ_iff_deriv.mpr ⟨fun t => (flat_deriv p t).differentiableAt, by simp, ?_⟩
        rw [show deriv (fun t => p.eval t⁻¹ * flat t) = fun t => (X ^ 2 * (p - derivative p)).eval t⁻¹ * flat t from funext fun t => (flat_deriv p t).deriv]
        exact ih _
  refine contDiff_infty.mpr fun m => ?_
  simpa using all m 1

/-- From zero at t = 0 to one at t = 1. -/
noncomputable def ramp (t : ℝ) : ℝ := flat t / (flat t + flat (1 - t))

theorem ramp_pos (t : ℝ) : 0 < flat t + flat (1 - t) := by
  rcases le_or_gt t 0 with h | h
  · exact add_pos_of_nonneg_of_pos (flat_nonneg _) (flat_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (flat_pos h) (flat_nonneg _)

theorem ramp_smooth : ContDiff ℝ ∞ ramp := flat_smooth.div (flat_smooth.add (flat_smooth.comp (contDiff_const.sub contDiff_id))) fun t => (ramp_pos t).ne'

theorem ramp_range (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨div_nonneg (flat_nonneg _) (ramp_pos t).le, (div_le_one (ramp_pos t)).mpr (le_add_of_nonneg_right (flat_nonneg _))⟩

theorem ramp_one {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  have := flat_pos (by linarith : 0 < t)
  rw [ramp, flat_zero (by linarith : 1 - t ≤ 0), add_zero, div_self this.ne']

theorem ramp_zero {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by rw [ramp, flat_zero h, zero_div]

variable {n : ℕ}

/-- **The cutoff**: one up to the amplitude R, and zero from 2 R on. -/
noncomputable def cut (R : ℝ) (x : Shape n) : ℝ := ramp (2 - ‖x‖ ^ 2 / R ^ 2)

theorem cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut (n := n) R) := ramp_smooth.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem cut_range (R : ℝ) (x : Shape n) : 0 ≤ cut R x ∧ cut R x ≤ 1 := ramp_range _

theorem cut_one {R : ℝ} (R0 : 0 < R) {x : Shape n} (h : ‖x‖ ≤ R) : cut R x = 1 := by
  refine ramp_one ?_
  have := (div_le_one (by positivity : 0 < R ^ 2)).mpr (pow_le_pow_left₀ (norm_nonneg x) h 2)
  linarith

theorem cut_zero {R : ℝ} (R0 : 0 < R) {x : Shape n} (h : 2 * R ≤ ‖x‖) : cut R x = 0 := by
  refine ramp_zero ?_
  have : 2 ≤ ‖x‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h 2
    nlinarith [sq_nonneg R]
  linarith

theorem cut_bounded {R : ℝ} (R0 : 0 < R) : HasCompactSupport (cut (n := n) R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Shape n) (2 * R)) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (cut_zero R0 (by linarith))

/-- Where the cutoff is not zero, the wider one is one. -/
theorem cut_wide {R : ℝ} (R0 : 0 < R) {x : Shape n} (h : cut R x ≠ 0) : cut (2 * R) x = 1 := by
  refine cut_one (by linarith) ?_
  by_contra k
  exact h (cut_zero R0 (by linarith))

#print axioms flat_smooth
#print axioms cut_smooth
#print axioms cut_wide
end Cutoff
