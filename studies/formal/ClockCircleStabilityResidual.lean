import Formal.ClockCircleStabilityGrowth

/-!
Keep the discarded contribution from every off-diagonal chord. After subtracting the regular polygon, the residual controls the full excess.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}


theorem chord (h : 1 < u) (x : ℝ) (m : ℕ) :
    kernel (cos (2*x)) m +
      (if sin x = 0 then 2*(m:ℝ)^2/(u-1) else 0) ≤
    (u+1) * (kernel (cos (2*x)) m / (u-cos (2*x))) := by
  have r : 0 < u-1 := sub_pos.mpr h
  by_cases a : sin x = 0
  · rw [if_pos a,PhaseCircle.double,a]
    norm_num [peak]
    apply le_of_eq
    field_simp
    ring
  rw [if_neg a,add_zero,← mul_div_assoc,le_div_iff₀
    (sub_pos.mpr ((cos_le_one _).trans_lt h)),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [neg_one_le_cos (2*x)])
    (nonnegative _ _)

theorem keep (h : 1 < u) (g : Admissible m w a) :
    average w a m + atom w a * (2*(m:ℝ)^2/(u-1)) ≤ (u+1)*residual w a u m := by
  rw [PhaseCircle.average,PhaseCircle.atom,PhaseCircle.residual,sum_mul,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have z := mul_le_mul_of_nonneg_left (chord h (a i) m) (g.weights i)
  simpa only [mul_add,ite_mul,mul_ite,mul_zero,zero_mul,mul_left_comm (w i) (u+1)]
    using z

theorem retain (h : 1 < u) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    excess m w a ≤ (u+1)*(residual w a u m - residual v b u m) := by
  have s := PhaseCircle.all (a:=b) h e.weights m
  rw [exact_mean e.cancels le_rfl,← c] at s
  have z : (m:ℝ)*(∑ i, w i)*(2/(u-1)) ≤ atom w a * (2*(m:ℝ)^2/(u-1)) := by
    have y := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left g.diagonal (Nat.cast_nonneg m))
      (show 0 ≤ 2/(u-1) by have := sub_pos.mpr h;positivity)
    exact y.trans_eq (by ring)
  have j : (u+1)*((m:ℝ)*(∑ i, w i)/(u-1)) =
      m*(∑ i, w i) + m*(∑ i, w i)*(2/(u-1)) := by
    have := sub_pos.mpr h
    field_simp
    ring
  have x := mul_le_mul_of_nonneg_left s (by linarith only [h] : 0 ≤ u+1)
  rw [j] at x
  unfold excess
  linarith only [x,z,keep h g]

end ClockNetwork.CircleStability
