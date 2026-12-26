import ClockFlow.BandWave

/-! Temporal offsets here are polynomial degrees. This is a scalar
identity on the entire excited band, including both endpoint atoms. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset Distance
variable {x : ℝ}

def moment (k : ℕ) (x : ℝ) := if |x| < 1 then wave k x else 0

theorem wave_shift (h : |x| < 1) (j k : ℕ) :
    Tendsto (avg fun n => wave (n+j+k) x * wave (n+j) x) atTop (𝓝 (wave k x/2)) := by
  have u := (avg_const (wave k x)).add (twice_frequency h (2*j+k))
  have w (n : ℕ) : wave (n+j+k) x * wave (n+j) x =
      (1/2)*(wave k x + wave (2*n+(2*j+k)) x) := by
    rw [product_wave h.le,show 2*(n+j)+k=2*n+(2*j+k) by omega]
    ring
  simp_rw [w,avg_scale,avg_add]
  rw [show wave k x/2=(1/2)*(wave k x+0) by ring]
  exact u.const_mul (1/2:ℝ)

theorem cross_zero (h : |x| < 1) (j k : ℕ) :
    Tendsto (fun n => mute (n+j+k) x * mute (n+j) x -
      wave (n+j+k) x * wave (n+j) x) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h
  apply squeeze_zero_norm (a := fun n : ℕ => 2*|x|^(n+j+k)+|x|^(n+j))
  · intro n
    dsimp only
    have e : mute (n+j+k) x*mute (n+j) x-wave (n+j+k) x*wave (n+j) x =
        -x^(n+j+k)*mute (n+j) x-wave (n+j+k) x * x^(n+j) := by unfold mute; ring
    rw [e,Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_pow,mul_comm (2:ℝ) (|x| ^ (n+j+k))]
    exact add_le_add (mul_le_mul_of_nonneg_left (mute_bound h.le _) (by positivity))
      (mul_le_of_le_one_left (by positivity) (Distance.bounded h.le _))
  simpa [Nat.add_assoc,Function.comp_def] using
    ((a.comp (tendsto_add_atTop_nat (j+k))).const_mul 2).add (a.comp (tendsto_add_atTop_nat j))

theorem mute_pair (h : |x| ≤ 1) (j k : ℕ) :
    Tendsto (avg fun n => mute (n+j+k) x * mute (n+j) x) atTop (𝓝 (moment k x/2)) := by
  rcases h.eq_or_lt with p|p
  · simp only [moment,if_neg (not_lt.mpr p.ge),mute_edge p,zero_mul,zero_div]
    exact avg_const 0
  have e := avg_zero (cross_zero p j k)
  rw [avg_sub] at e
  rw [moment,if_pos p]
  simpa using e.add (wave_shift p j k)

def trial (k : ℕ) (u : ℝ) (n : ℕ) (x : ℝ) := mute (n+k) x + u*mute n x

theorem trial_limit (h : |x| ≤ 1) (k : ℕ) (u : ℝ) :
    Tendsto (avg fun n => (trial k u n x)^2) atTop
      (𝓝 ((moment 0 x+2*u*moment k x+u^2*moment 0 x)/2)) := by
  have e (n : ℕ) : trial k u n x ^2 = mute (n+k) x*mute (n+k) x +
      2*u*(mute (n+k) x*mute n x)+u^2*(mute n x*mute n x) := by unfold trial; ring
  simp_rw [e,avg_add,avg_scale]
  have z := ((mute_pair h k 0).add ((mute_pair h 0 k).const_mul (2*u))).add
    ((mute_pair h 0 0).const_mul (u^2))
  convert z using 2
  ring

end ClockFlow.Sustained
