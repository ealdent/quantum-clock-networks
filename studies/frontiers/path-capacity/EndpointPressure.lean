import Frontiers.path_capacity.extensions.ZeroRadius

/-! When one gap approaches π, all the dates must move towards the two ends of the window. -/
namespace ClockStationary
open Real Finset
noncomputable section
namespace Dates
variable {K : Type} [Fintype K] (A : Dates K)

theorem slope (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*1*|(x-y)/2| := mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one _)
      (by norm_num)) abs_sin_le_abs (abs_nonneg _) (by norm_num)
    _ = _ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring

theorem sine_slope (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  have h := slope (π/2 - x) (π/2 - y)
  rwa [cos_pi_div_two_sub,cos_pi_div_two_sub,show π/2 - x - (π/2 - y) = -(x-y) by ring,
    abs_neg] at h

def slack : ℝ := ∑ k, A.w k * (π/2 - A.y k)

theorem slack_pos : 0 ≤ A.slack :=
  sum_nonneg fun k _ => mul_nonneg (A.pos k).le (sub_nonneg.mpr (A.hi k))

theorem chord (k) : π/2 - A.y k ≤ π/2 * cos (A.y k) := by
  have h := mul_le_sin (sub_nonneg.mpr (A.hi k)) (sub_le_self _ (A.lo k))
  rw [sin_pi_div_two_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
  linarith

theorem tilt {g : ℝ} (pg : 1 ≤ g) (k) :
    cos (A.y k) ≤ cos (g*A.y k) + π/2 * (g-1) := by
  have h := (neg_le_abs _).trans (slope (g*A.y k) (A.y k))
  rw [abs_of_nonneg (by nlinarith [A.lo k] : 0 ≤ g*A.y k - A.y k)] at h
  linarith [mul_le_mul_of_nonneg_right (A.hi k) (sub_nonneg.mpr pg)]

theorem concentrate {g : ℝ} (pg : 1 ≤ g) (hg : A.zero g) :
    A.slack ≤ π^2/4 * (g-1) := by
  have k (i) : A.w i * (π/2 - A.y i) ≤
      π/2 * (A.w i * cos (g * A.y i)) + A.w i * (π^2/4 * (g-1)) := by
    have v := (A.chord i).trans (mul_le_mul_of_nonneg_left (A.tilt pg i)
      (by positivity))
    linarith only [mul_le_mul_of_nonneg_left v (A.pos i).le]
  have h := sum_le_sum (s := univ) fun i _ => k i
  unfold zero at hg
  rw [sum_add_distrib,← Finset.mul_sum,hg,mul_zero,zero_add,A.average] at h
  exact h

theorem endpoint {h : ℝ} (hh : A.zero h) : |cos (h*(π/2))| ≤ |h| * A.slack := by
  unfold zero at hh
  have f (k) : |A.w k * (cos (h*(π/2)) - cos (h*A.y k))| ≤
      |h| * (A.w k * (π/2 - A.y k)) := by
    rw [abs_mul,abs_of_pos (A.pos k),mul_left_comm |h|]
    apply mul_le_mul_of_nonneg_left _ (A.pos k).le
    refine (slope _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (A.hi k))]
  have e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => f i)
  simp only [mul_sub (A.w _) (cos _),sum_sub_distrib,A.average,hh,sub_zero,
    ← Finset.mul_sum] at e
  exact e

end Dates

end
end ClockStationary
