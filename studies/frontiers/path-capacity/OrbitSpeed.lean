import Frontiers.path_capacity.extensions.OrbitMesh

/-! Small-step limit to exact total length. This only needs the
limit for the sine of the angle. Fixed points have speed zero. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section

def linear_speed (a : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → Tendsto (fun n : ℕ => (n:ℝ)*a (b/n)) atTop (𝓝 (v*b))

theorem unscale (x : ℝ) : x * Real.sinc x = sin x := by
  by_cases e : x = 0
  · simp [e]
  rw [sinc_of_ne_zero e,mul_div_cancel₀ _ e]

theorem sine_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * sin (c/n)) atTop (𝓝 c) := by
  have h : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := (continuous_sinc.tendsto _).comp h
  rw [sinc_zero] at u
  have k := u.const_mul c
  rw [mul_one] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change c * sinc (c/n) = n * sin (c/n)
  rw [← unscale,← mul_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable {a : ℝ → ℝ} {v : ℝ}
theorem speed_of_sine (zero : a 0 = 0) (regular : ContinuousAt a 0)
    (h : linear_speed (fun s => sin (a s)) v) : linear_speed a v := by
  intro b hb
  have z : Tendsto (fun n : ℕ => b / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => sinc (a (b/n))) atTop (𝓝 1) := by
    simpa only [zero,sinc_zero] using (continuous_sinc.tendsto _).comp
      (regular.tendsto.comp z)
  have w := (h b hb).div l one_ne_zero
  rw [div_one] at w
  refine w.congr' ?_
  filter_upwards [l.eventually_ne one_ne_zero] with n hn
  change n * sin (a (b/n)) / sinc (a (b/n)) = n * a (b/n)
  rw [← unscale,← mul_assoc,mul_div_cancel_right₀ _ hn]

theorem orbit_length {d : ℕ} [NeZero d] (R : Source Interval d)
    (step : ∀ x y : Interval, turn (R.state x) (R.state y) = a (y.val - x.val))
    (k : linear_speed a v) (p : 0 ≤ v) (L : ℝ) :
    R.budget L ↔ v ≤ L := by
  constructor
  · intro h
    have l := k 1 zero_le_one
    rw [mul_one] at l
    exact le_of_tendsto l (Eventually.of_forall (lower R a step h))
  intro h
  have b : R.budget v := by
    apply R.speed p
    intro x y u
    apply ge_of_tendsto (k _ (sub_nonneg.mpr u))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact split_steps R a step x y u n hn
  exact fun n t g => (b n t g).trans h

end
end PathClock
