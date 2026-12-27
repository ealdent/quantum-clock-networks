import Frontiers.path_capacity.extensions.EndpointPressure

/-! Quantitative separation beyond the first zero. -/
namespace ClockStationary
open Real Finset
noncomputable section
namespace Dates
variable {K : Type} [Fintype K] (A : Dates K)

theorem sine_zeroes {h k : ℝ} (hh : A.zero h) (hk : A.zero k) :
    |sin ((k-h)*(π/2))| ≤ (|h|+|k|) * A.slack := by
  rw [sub_mul,sin_sub,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (A.endpoint hh)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (A.endpoint hk)

theorem right_angle {x : ℝ} (h : 1 ≤ |x|) :
    1 - π/2 * (|x|-1) ≤ |sin (x*(π/2))| := by
  have t := (le_abs_self _).trans (sine_slope (π/2) (|x| *(π/2)))
  rw [sin_pi_div_two,abs_of_nonpos (by nlinarith [pi_pos] : π/2 - |x| *(π/2) ≤ 0)] at t
  have m : sin (|x| *(π/2)) ≤ |sin (x*(π/2))| := by
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]; exact le_abs_self _
    rw [abs_of_nonpos p,neg_mul,sin_neg]
    exact neg_le_abs _
  linarith

/-- A nearly minimal gap drives a third occupied energy far away,
even though its population may be arbitrarily small. -/
theorem repel {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r)
    (hr : 1 ≤ r) (ab : a ≠ b)
    (u : A.zero (a-b)) (v : A.zero (c-b)) (w : A.zero (c-a)) :
    1 / (12*r) ≤ |a-b| - 1 := by
  have p := A.pair ab u
  have h := A.sine_zeroes w v
  rw [show c-b-(c-a)=a-b by ring] at h
  have k : |c-a|+|c-b| ≤ 4*r := by linarith [abs_sub c a,abs_sub c b]
  have m := (right_angle p).trans (h.trans (mul_le_mul k
    (A.concentrate p ((A.even _).mpr u)) A.slack_pos (by linarith)))
  have d : π^2 < 10 := by nlinarith [pi_lt_d2,pi_pos]
  have e : π / 2 + r*π^2 ≤ 12*r := by nlinarith [pi_lt_d2]
  rw [div_le_iff₀ (by linarith : 0 < 12*r)]
  linarith only [m,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr p)]

end Dates

end
end ClockStationary
