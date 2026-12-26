import ClockFlow.Sustain

/-! The loss of a factor of two for a clock supporting arbitrarily
long records. The input is the scalar variational test for one law. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset Distance MeasureTheory
variable {q C b : ℝ} {f : ℕ → ℝ}

def pole (q : ℝ) := (q+q⁻¹)/2

theorem scaled_wave (p : 0 < q) (n : ℕ) :
    q^n * wave n (pole q) = ((q^2)^n+1)/2 := by
  rw [pole,exterior p,← pow_mul,Nat.mul_comm,pow_mul]
  field_simp

theorem mute_limit (p : 0 < q) (r : q < 1) :
    Tendsto (fun n => q^n*mute n (pole q)) atTop (𝓝 (1/2)) := by
  have w : q*pole q = (q^2+1)/2 := by rw [pole]; field_simp
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (show q^2 < 1 by nlinarith)
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q*pole q by rw [w]; positivity)
    (by rw [w]; nlinarith)
  simp only [mute,mul_sub,scaled_wave p,← mul_pow]
  simpa using (((a.add_const (1:ℝ)).div_const 2).sub e)

theorem trial_peak (p : 0 < q) (r : q < 1) (k : ℕ) (u : ℝ) :
    Tendsto (fun n => (q^(n+k)*trial k u n (pole q))^2) atTop (𝓝 (((1+u*q^k)/2)^2)) := by
  have e := mute_limit p r
  have l := ((e.comp (tendsto_add_atTop_nat k)).add (e.const_mul (u*q^k))).pow 2
  rw [show (1+u*q^k)/2 = (1:ℝ)/2+u*q^k*(1/2) by ring]
  apply l.congr'
  filter_upwards with n
  simp only [trial,Function.comp_apply,pow_add]
  ring

variable {μ : Measure Band} [IsProbabilityMeasure μ]

structure Tail (q C : ℝ) (f : ℕ → ℝ) (μ : Measure Band) : Prop where
  pos : 0 < q
  small : q < 1
  price : 0 < C
  prob : ∀ n, 0 ≤ f n
  single : ∀ n, (q^n*wave n (pole q))^2 * f n ≤ C
  joint : ∀ n k u, (q^(n+k)*trial k u n (pole q))^2 * f (n+k) ≤ C*score μ k u n

namespace Tail
variable (T : Tail q C f μ)
include T

omit [IsProbabilityMeasure μ] in
theorem uniform (n : ℕ) : |f n| ≤ 4*C := by
  have w := T.single n
  rw [scaled_wave T.pos] at w
  rw [abs_of_nonneg (T.prob _)]
  have e : (1:ℝ)/4 ≤ (((q^2)^n+1)/2)^2 := by
    have p : 0 ≤ (q^2)^n := by positivity
    nlinarith
  linarith [mul_le_mul_of_nonneg_right e (T.prob n)]

theorem constrain (h : reaches f b) (k : ℕ) (u : ℝ) :
    b*(1+u*q^k)^2 ≤ 2*C*(interior μ 0+2*u*interior μ k+u^2*interior μ 0) := by
  have e := h.bound k T.uniform (trial_peak T.pos T.small k u) (sq_nonneg _)
    (g := fun n => C*score μ k u n)
    (by rw [avg_scale]; exact (cost_limit μ k u).const_mul C)
    (fun i => T.joint i k u)
  linarith

theorem ceiling (h : reaches f b) : b ≤ 2*C*interior μ 0 := by
  simpa using T.constrain h 0 0

theorem price_bound (h : reaches f b) : b ≤ 2*C := by
  have p := T.price
  exact (T.ceiling h).trans (mul_le_of_le_one_right (by positivity) (total_bound _))

end Tail
end ClockFlow.Sustained
