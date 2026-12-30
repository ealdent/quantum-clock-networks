import ModularTime.PositiveLimit

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

def tone (k : ℕ) (h u y : ℝ) := sin (u*y) * (1-cos (h*y))^k
def wave (k : ℕ) (h y : ℝ) := y^(2*k+1)*(sinc (h*y/2)^2)^(k+1)

theorem tone_bound (k : ℕ) (h u y : ℝ) : ‖tone k h u y‖ ≤ 2^k := by
  unfold tone
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  have s : |1-cos (h*y)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos (h*y),cos_le_one (h*y)]
  simpa using mul_le_mul (abs_sin_le_one (u*y)) (pow_le_pow_left₀ (abs_nonneg _) s k)
    (by positivity) (by norm_num)

theorem wave_limit (k : ℕ) (y : ℝ) :
    Tendsto (fun h => wave k h y) (𝓝[>] 0) (𝓝 (y^(2*k+1))) := by
  have c : Continuous (fun h => wave k h y) :=
    continuous_const.mul ((continuous_sinc.comp
      ((continuous_id.mul continuous_const).div_const 2)).pow 2 |>.pow (k+1))
  simpa [ContinuousWithinAt,wave] using c.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))

theorem wave_above {y m : ℝ} (hm : 0 ≤ m) (a : -m ≤ y) (k : ℕ) (h : ℝ) :
    -(m^(2*k+1)) ≤ wave k h y := by
  have p : 0 ≤ (sinc (h*y/2)^2)^(k+1) := by positivity
  have r : sinc (h*y/2)^2 ≤ 1 := by
    have b := abs_sinc_le_one (h*y/2)
    nlinarith [sq_abs (sinc (h*y/2)),abs_nonneg (sinc (h*y/2))]
  have u := pow_le_one₀ (sq_nonneg _) r (n := k+1)
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have q := odd.strictMono_pow.monotone a
  rw [odd.neg_pow] at q
  unfold wave
  nlinarith only [mul_le_mul_of_nonneg_right q p,
    mul_le_mul_of_nonneg_left u (show 0 ≤ m^(2*k+1) by positivity)]

private theorem base (h y : ℝ) :
    1-cos (h*y) = h^2/2*y^2*(sinc (h*y/2)^2) := by
  have a := sin_sq_eq_half_sub (h*y/2)
  rw [show 2*(h*y/2) = h*y by ring] at a
  have u : sin (h*y/2) = h*y/2*sinc (h*y/2) := by
    by_cases z : h*y/2=0
    · simp [z]
    rw [sinc_of_ne_zero z,mul_div_cancel₀ _ z]
  rw [u] at a
  linarith

theorem average (k : ℕ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    wave k h y = (2/h^2)^(k+1) * ∫ u in Ioc 0 h, tone k h u y := by
  rw [← intervalIntegral.integral_of_le hh.le]
  unfold tone wave
  by_cases a : y=0
  · simp [a]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_right sin a,
    integral_sin,zero_mul,cos_zero,smul_eq_mul,base]
  rw [pow_add,pow_one,pow_mul,pow_succ,pow_succ]
  simp only [mul_pow,div_pow]
  field_simp
  ring

end
end ModularTime.Orientation
