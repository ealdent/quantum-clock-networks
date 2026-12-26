import ClockFlow.Adjacent

/-! Necessity of incompatible adjacent observations at both ports.
One return at +1 is enough to make this quantitative. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

namespace Polar
variable (P : Polar E)

theorem gram (x y : E) : inner ℝ x (P.C y)^2 ≤ inner ℝ x (P.C x) * inner ℝ y (P.C y) := by
  rcases (P.positive y).eq_or_lt with e|p
  · have d : P.C y = 0 := by
      apply norm_eq_zero.mp
      nlinarith [P.dominates y]
    rw [d,inner_zero_right,inner_zero_right]
    norm_num
  let u := inner ℝ y (P.C y)
  let v := inner ℝ x (P.C y)
  have h := P.positive (u • x - v • y)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right] at h
  rw [real_inner_comm (P.C x) y,P.symm] at h
  apply le_of_mul_le_mul_left _ p
  unfold u v at h
  linarith

theorem imbalance (x y : E) :
    P.probe x y (-1) - P.probe x y 1 = 4 * inner ℝ (P.R y) (P.C (P.R x)) := by
  rw [probe,probe,← neg_neg (inner ℝ _ _ - _),neg_sub,← inner_sub_right,← map_sub,
    P.velocity,map_smul,real_inner_smul_right,neg_mul_eq_mul_neg,← P.skew]

theorem trade (x y : E) :
    (P.probe x y (-1) - P.probe x y 1)^2 ≤
      4 * (-P.probe x x 1) * (-P.probe y y 1) := by
  rw [P.imbalance,P.adjacent_cost,P.adjacent_cost]
  nlinarith [P.gram (P.R y) (P.R x)]

theorem two_apart (x : E) :
    ‖tick P.U 2 x - x‖ ^ 2 ≤ 8 * (-P.probe x x 1) := by
  have e : tick P.U 2 x - x =
      P.U (tick P.U 1 x-tick P.U (-1) x) := by
    rw [map_sub,← P.clock_step,← P.clock_step,← join,← join,add_neg_cancel,origin]
    rfl
  rw [e,P.U.norm_map,P.velocity,norm_smul,Real.norm_eq_abs,P.adjacent_cost]
  norm_num
  linarith [P.dominates (P.R x)]

theorem period (x : E) (h : P.probe x x 1 = 0) (i : ℤ) :
    tick P.U (i+2) x = tick P.U i x := by
  have e := P.two_apart x
  rw [h] at e
  have v : tick P.U 2 x = x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [join,v]

theorem necessary (x y : E) (p : P.probe x y (-1) ≠ P.probe x y 1) :
    P.probe x x 1 < 0 ∧ P.probe y y 1 < 0 := by
  have h := lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr p)) (P.trade x y)
  have a : 0 ≤ -P.probe x x 1 := by rw [P.adjacent_cost]; exact mul_nonneg two_pos.le (P.positive _)
  have b : 0 ≤ -P.probe y y 1 := by rw [P.adjacent_cost]; exact mul_nonneg two_pos.le (P.positive _)
  constructor
  · by_contra! d
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr d)) b)) h
  by_contra! d
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) a) (neg_nonpos.mpr d))) h

end Polar
end ClockFlow.Arrow
