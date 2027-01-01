import ModularTime.AreaHistoryTail

/-! A clock reading is a point evaluation along an interaction-picture
history. The weights below are a = occupation / E, b = derivative
weight / D². The proof is scalar, so real and imaginary components
can be summed separately in any occupation basis. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Set MeasureTheory Filter
open scoped Interval
set_option maxHeartbeats 1200000

def weight (a b : ℝ) := min a √(a*b)

variable {a b r s t : ℝ}

theorem nonneg (ha : 0 ≤ a) (b : ℝ) : 0 ≤ weight a b := le_min ha (sqrt_nonneg _)

theorem local_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    |weight a b * (2*x*y)| ≤ a*x^2 + b*y^2 := by
  have h1 := pow_le_pow_left₀ (nonneg ha b) (min_le_right a √(a*b)) 2
  change weight a b ^ 2 ≤ _ at h1
  rw [Real.sq_sqrt (mul_nonneg ha hb)] at h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [sq_nonneg (a*x^2-b*y^2),mul_le_mul_of_nonneg_right h1 (sq_nonneg (2*x*y))]

theorem motion {f g u : ℝ → ℝ} (hg : Continuous g) (hu : Continuous u)
    (hd : ∀ z, HasDerivAt f (g z) z) (hb : ∀ z, |g z| ≤ u z)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |f t-f s| ≤ ∫ z in (0:ℝ)..1, u z := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      |f y-f x| ≤ ∫ z in (0:ℝ)..1, u z := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hg.intervalIntegrable _ _)]
    apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
    apply le_trans (intervalIntegral.integral_mono_on hxy (hg.abs.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _) (fun z _ => hb z))
    exact intervalIntegral.integral_mono_interval hx hxy hy
      (Eventually.of_forall (fun z => (abs_nonneg _).trans (hb z))) (hu.intervalIntegrable _ _)
  rcases le_total s t with h|h
  · exact step s t hs.1 h ht.2
  rw [abs_sub_comm]
  exact step t s ht.1 h hs.2

theorem trace (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : ℝ → ℝ} (hx : Continuous x)
    (hy : Continuous y) (hd : ∀ z, HasDerivAt x (y z) z)
    (ht : t ∈ Icc (0:ℝ) 1) :
    weight a b * (x t)^2 ≤
      2*(∫ z in (0:ℝ)..1, a*(x z)^2) + ∫ z in (0:ℝ)..1, b*(y z)^2 := by
  let f := fun z => weight a b * (x z)^2
  let g := fun z => weight a b * (2*x z*y z)
  let u := fun z => a*(x z)^2 + b*(y z)^2
  have hg : Continuous g := by unfold g; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hf (z : ℝ) : HasDerivAt f (g z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one,f,g] using
      ((hd z).pow 2).const_mul (weight a b)
  let B := ∫ z in (0:ℝ)..1, u z
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f t-B ≤ a*(x s)^2 := by
    have hh : |f t-f s| ≤ B := motion hg hu hf (fun z => local_bound ha hb _ _) hs ht
    have he : f s ≤ a*(x s)^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith only [(abs_le.mp hh).2,he]
  have h1 : Continuous (fun z => a*(x z)^2) := by fun_prop
  have h2 : Continuous (fun z => b*(y z)^2) := by fun_prop
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (intervalIntegrable_const (c:=f t-B)) (h1.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h3
  unfold B u at h3
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at h3
  change f t ≤ _
  linarith only [h3]

end ModularTime.Gowdy.ClockTrace
