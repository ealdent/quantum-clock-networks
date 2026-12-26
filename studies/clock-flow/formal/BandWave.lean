import ClockFlow.Averages

/-! Subtracting x^n removes the two band edges without spending a
degree. On the interior only the difference frequency survives. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset Distance
variable {x : ℝ}

def mute (n : ℕ) (x : ℝ) := wave n x - x^n

theorem wave_cont (n : ℕ) : Continuous (wave n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave,continuous_const]
  | one => exact continuous_id
  | more i a b => simp only [wave]; fun_prop

theorem mute_cont (n : ℕ) : Continuous (mute n) :=
  (wave_cont n).sub (continuous_id.pow n)

theorem mute_edge (h : |x| = 1) (n : ℕ) : mute n x = 0 := by
  unfold mute
  apply sub_eq_zero.mpr
  have p : x^2 = 1 := by rw [← sq_abs,h,one_pow]
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more i a b =>
    rw [wave,b,a,pow_succ,pow_add,p]
    linear_combination 2*x^i*p

theorem mute_bound (h : |x| ≤ 1) (n : ℕ) : |mute n x| ≤ 2 := by
  have u : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  exact (abs_sub _ _).trans (by linarith [Distance.bounded h n])

theorem twice_frequency (h : |x| < 1) (k : ℕ) :
    Tendsto (avg (fun n => wave (2*n+k) x)) atTop (𝓝 0) := by
  let a := arccos x
  have t := abs_lt.mp h
  have c : cos a = x := cos_arccos t.1.le t.2.le
  have s : 0 < sin a := by
    rw [show sin a = √(1-x^2) from sin_arccos _]
    exact sqrt_pos.mpr (by nlinarith [t.1,t.2])
  let u := fun n : ℕ => sin (((2*n+k:ℕ):ℝ)*a-a)
  have e (n : ℕ) : 2*sin a * wave (2*n+k) x = u (n+1)-u n := by
    rw [← c,on_circle]
    unfold u
    rw [show ((2*(n+1)+k:ℕ):ℝ)*a-a = ((2*n+k:ℕ):ℝ)*a+a by push_cast; ring,
      sin_add,sin_sub]
    ring
  have d : (fun n : ℕ => 2*sin a*avg (fun j => wave (2*j+k) x) n) =
      (fun n : ℕ => (u n-u 0)/n) := by
    funext n
    simp only [avg,← mul_div_assoc,mul_sum,e,sum_range_sub]
  have w : Tendsto (fun n : ℕ => 2*sin a*avg (fun j => wave (2*j+k) x) n)
      atTop (𝓝 0) := by
    rw [d]
    apply bounded_over (c := 2)
    intro n
    have small (j : ℕ) : |u j| ≤ 1 := abs_sin_le_one _
    exact (abs_sub _ _).trans (by linarith [small n,small 0])
  simpa [mul_div_cancel_left₀ _ (show 2*sin a ≠ 0 by positivity)] using w.div_const (2*sin a)

theorem product_wave (h : |x| ≤ 1) (n k : ℕ) :
    wave (n+k) x * wave n x = (wave k x + wave (2*n+k) x)/2 := by
  have e := cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  rw [← e]
  simp only [on_circle]
  set a := arccos x
  rw [show ((2*n+k:ℕ):ℝ)*a = ((n+k:ℕ):ℝ)*a+(n:ℝ)*a by push_cast; ring,
    show (k:ℝ)*a = ((n+k:ℕ):ℝ)*a-(n:ℝ)*a by push_cast; ring,cos_add,cos_sub]
  ring

end ClockFlow.Sustained
