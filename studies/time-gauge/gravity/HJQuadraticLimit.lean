import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quadratic limit from a tested second derivative

The mean value inequality only uses differentiability near zero and a
derivative of the first derivative at zero. There is no assumption of
an analytic Taylor expansion.
-/
namespace ADM.Quantum.HJ
open Filter Set
open scoped Topology

theorem quadratic_limit {f g : ℝ → ℝ} {d : ℝ}
    (he : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hd : HasDerivAt g d 0)
    (hf : f 0 = 0) (hg : g 0 = 0) :
    Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 (d/2)) := by
  let r (t : ℝ) := f t - d/2 * t^2
  let r' (t : ℝ) := g t - t*d
  have dr : ∀ᶠ t in 𝓝 0, HasDerivAt r (r' t) t := by
    filter_upwards [he] with t ht
    have e := ht.sub (((hasDerivAt_id' t).pow 2).const_mul (d/2))
    convert e using 1
    dsimp [r']
    norm_num
    ring
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ‖r' t‖ ≤ ε/2 * ‖t‖ := by
    simpa only [hg, sub_zero, smul_eq_mul, r'] using
      (hasDerivAt_iff_isLittleO.mp hd).def (half_pos hε)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (dr.and small)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ), self_mem_nhdsWithin] with x hx hne
  let I := Icc (-|x|) |x|
  have short (y : ℝ) (hy : y ∈ I) : |y| ≤ |x| := abs_le.mpr hy
  have sub (y : ℝ) (hy : y ∈ I) : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact (short _ hy).trans_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx)
  have u : ‖r x - r 0‖ ≤ ε/2 * |x| * ‖x - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := r')
      (fun y hy => (h (sub y hy)).1.hasDerivWithinAt) (fun y hy => ?_) (convex_Icc _ _)
      (abs_le.mp (by rw [abs_zero]; exact abs_nonneg x)) (abs_le.mp le_rfl)
    exact (h (sub y hy)).2.trans
      (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact short _ hy) (half_pos hε).le)
  have rz : r 0 = 0 := by simp [r, hf]
  rw [rz, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at u
  have xn : x ≠ 0 := hne
  rw [Real.dist_eq, div_sub' (pow_ne_zero 2 xn), mul_comm (x^2), abs_div, abs_of_pos (sq_pos_of_ne_zero xn)]
  exact (div_lt_iff₀ (sq_pos_of_ne_zero xn)).mpr
    (u.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (sq_pos_of_ne_zero xn)))

#print axioms quadratic_limit
end ADM.Quantum.HJ
