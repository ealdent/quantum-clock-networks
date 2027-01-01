import ClockFlow.RareLower

/-! Both sides in the same units. The probability ratio excludes
zero denominators. The compression to scalar data is in SecondOrder. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

open Filter Topology

theorem probability (a : Trial p q H b r f k c m y D) (h : 64 ≤ E) (w : p+q ≤ E) :
    y^2*r ≤ exp (2*(target E+margin E))*(eps H^2*r) := by
  have o := upper a h w
  have u : y ≤ exp (target E+margin E)*eps H := by
    rw [eps,← exp_add,← log_le_iff_le_exp a.volume]
    linarith
  have i := pow_le_pow_left₀ a.volume.le u 2
  rw [mul_pow,← exp_nat_mul] at i
  norm_num at i
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right i a.rpos.le

/-- The gap between the proved upper and lower probabilities,
as a ratio, tends to one. -/
theorem tight :
    Tendsto (fun E => exp (2*(target E+margin E))/exp (2*(target E-margin E)))
      atTop (𝓝 1) := by
  have t := (continuous_exp.tendsto _).comp (negligible.const_mul 4)
  simp only [mul_zero,exp_zero] at t
  apply t.congr'
  filter_upwards with x
  rw [Function.comp_apply,← exp_sub]
  congr 1
  ring

end ClockFlow.Rare
