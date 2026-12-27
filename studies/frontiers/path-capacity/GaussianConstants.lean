import Frontiers.path_capacity.extensions.GaussianPair

/-! Rational estimates on the two Gaussian tails outside the nearest pair. -/
namespace ClockStationary
open Real Finset
noncomputable section

theorem e_power (n : ℕ) (hn : n ≠ 0) : (2.718:ℝ)^n < exp n := by
  rw [← mul_one (↑n : ℝ),exp_nat_mul]
  exact pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) hn

theorem fall {r : ℝ} (hr : 4/3 ≤ r) : 201 * G (r+1) ≤ G r := by
  have k : (201:ℝ) < exp 7 := by
    have e := e_power 7 (by decide)
    norm_num at e
    linarith
  unfold G
  refine (mul_le_mul_of_nonneg_right k.le (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem tail_far {r : ℝ} (hr : 4/3 ≤ r) :
    201/100 * G r < (1/3) / (2*(1+4*(1/3))) := by
  have k : (19.6:ℝ) < exp 3 := by
    have e := e_power 3 (by decide)
    norm_num at e
    linarith
  have m : (28.14:ℝ) < exp (2*r^2) := by
    have eq : 2*r^2 = 3+(2*r^2-3) := by ring
    rw [eq,exp_add]
    have n : 1.5 ≤ exp (2*r^2-3) :=
      (show 1.5 ≤ 2*r^2-3+1 by nlinarith).trans (add_one_le_exp _)
    linarith [mul_le_mul k.le n (by norm_num) (exp_pos _).le]
  rw [G,neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith

theorem tail_close {r : ℝ} (hr : 3/2 ≤ r) :
    201/100 * G r < (1/(12*r)) / (2*(1+4*(1/(12*r)))) := by
  have k : (89:ℝ) < exp (9/2) := by
    have e := e_power 9 (by decide)
    norm_num at e
    have t : exp (9/2) * exp (9/2) = exp 9 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (9/2)]
  have m : 201/100 * (24*r+8) < exp (2*r^2) := by
    have eq : 2*r^2 = 9/2+(2*r^2-9/2) := by ring
    rw [eq,exp_add]
    have n : 0 ≤ 2*r^2-9/2+1 := by nlinarith
    have h := mul_le_mul k.le (add_one_le_exp _) n (exp_pos _).le
    nlinarith only [h,hr,sq_nonneg (r-3/2)]
  have p : 0 < r := by linarith
  rw [show (1/(12*r)) / (2*(1+4*(1/(12*r)))) = 1/(24*r+8) by field_simp; ring,
    G,neg_mul,exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by positivity)]
  linarith

end
end ClockStationary
