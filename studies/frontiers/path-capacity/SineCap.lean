import Frontiers.path_capacity.extensions.SelectedSpacing

/-! A sharp sine bound on the whole date window. A larger active gap gives strict loss, including after multiple turns. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

/-- Best conversion between length and binary advantage at half-gap x. -/
def gain (x : ℝ) := sin x / x

variable {x y : ℝ}

theorem gain_pos (h : 0 < x) (v : x ≤ π/2) : 0 < gain x :=
  div_pos (sin_pos_of_pos_of_lt_pi h (by linarith only [v,pi_pos])) h

theorem gain_falls (h : 0 < x) (u : x < y) (v : y ≤ π/2) : gain y < gain x := by
  have p := h.trans u
  have a : 0 < x/y := div_pos h p
  have b : x/y < 1 := (div_lt_one p).mpr u
  have r := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩
    ⟨p.le,by linarith [pi_pos]⟩ p.ne (sub_pos.mpr b) a (sub_add_cancel _ _)
  simp only [sin_zero,smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ p.ne'] at r
  rw [gain,gain,div_lt_div_iff₀ p h]
  have w := (div_lt_iff₀ p).mp (show x*sin y/y < sin x from by
    rw [mul_div_right_comm];exact r)
  rwa [mul_comm]

theorem sin_cap {a t : ℝ} (v : |a| ≤ π/2) (u : |t| ≤ 1) :
    |sin (a*t)| ≤ sin |a| := by
  have w : |a*t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) u
  have r := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ |a*t| by linarith [pi_pos,abs_nonneg (a*t)]) v w
  have p := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) ((w.trans v).trans
    (half_le_self pi_pos.le))
  rw [← abs_of_nonneg p] at r
  rcases le_total 0 (a*t) with h|h
  · rwa [abs_of_nonneg h] at r
  rwa [abs_of_nonpos h,sin_neg,abs_neg] at r

theorem strict_cap (h : 0 < x) (v : x ≤ π/2) {a t : ℝ} (u : |t| ≤ 1) (k : x < |a|) :
    |sin (a*t)| < |a| * gain x := by
  rcases le_or_gt |a| (π/2) with b|b
  · refine (sin_cap b u).trans_lt ?_
    have m := mul_lt_mul_of_pos_left (gain_falls h k b) (h.trans k)
    rwa [gain,mul_div_cancel₀ _ (h.trans k).ne'] at m
  have p : 2/π ≤ gain x := (le_div_iff₀ h).mpr (mul_le_sin h.le v)
  have f := mul_lt_mul_of_pos_right b (gain_pos h v)
  have z : 1 ≤ π/2 * gain x := by
    convert mul_le_mul_of_nonneg_left p pi_div_two_pos.le using 1
    field_simp
  exact (abs_sin_le_one _).trans_lt (z.trans_lt f)

theorem cap (h : 0 < x) (v : x ≤ π/2) {a t : ℝ} (u : |t| ≤ 1) (k : x ≤ |a|) :
    |sin (a*t)| ≤ |a| * gain x := by
  rcases k.eq_or_lt with w|w
  · subst x
    rw [gain,mul_div_cancel₀ _ h.ne']
    exact sin_cap v u
  exact (strict_cap h v u w).le

end
end ChosenDate
