import GowdyOrbitPackGram

/-! # A uniform near-identity estimate for common-translation projection -/
noncomputable section
namespace ADM.Gowdy.OrbitPack
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (sin cos exp)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

theorem budget_nonneg (S : Finset ℕ) (X Y : ℕ → ℝ) : 0 ≤ budget S X Y := by
  unfold budget
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem integrand_cont (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (r : ℝ) :
    Continuous (fun θ => exp (-r^2 / 4 * distanceSq S X Y X' Y' θ)) := by
  unfold distanceSq
  fun_prop

theorem cross_pos (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (r : ℝ) :
    0 < (∫ θ in (0:ℝ)..circumference,
      exp (-r^2 / 4 * distanceSq S X Y X' Y' θ)) / circumference :=
  div_pos (intervalIntegral.integral_pos circumference_pos
    (integrand_cont S X Y X' Y' r).continuousOn (fun _ _ => (Real.exp_pos _).le)
    ⟨0, Set.left_mem_Icc.mpr circumference_pos.le, Real.exp_pos _⟩) circumference_pos

/-- The fallback branch is never used, including at zero scale and empty support. -/
theorem weight_pos (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : 0 < weight S X Y r := by
  have h := cross_pos S X Y X Y r
  rw [← weight_sq] at h
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt sq_eq_zero_iff.mpr h.ne'))

private theorem circle_chord (x y φ : ℝ) :
    (x - (cos φ * x + sin φ * y))^2 + (y - (-sin φ * x + cos φ * y))^2 =
      2 * (x^2+y^2) * Beam.gap φ := by
  unfold Beam.gap
  linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq φ

theorem distance_bound (S : Finset ℕ) (X Y : ℕ → ℝ) (θ : ℝ) :
    distanceSq S X Y X Y θ ≤ budget S X Y * θ^2 := by
  rw [distanceSq, budget, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [circle_chord]
  exact (mul_le_mul_of_nonneg_left (Beam.gap_bound (freq i * θ))
    (show 0 ≤ 2 * (X i ^ 2 + Y i ^ 2) by positivity)).trans_eq (by ring)

variable {S : Finset ℕ} {X Y : ℕ → ℝ} {r C : ℝ}

theorem near_identity (hr : 1 ≤ r) (hc : budget S X Y ≤ C) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (1/r)) :
    exp (-C/4) ≤ exp (-r^2 / 4 * distanceSq S X Y X Y θ) := by
  have hr' := zero_lt_one.trans_le hr
  have h₀ := mul_nonneg hr'.le hθ.1
  have h₁ : r * θ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hr').mp hθ.2
  have h : r^2 * distanceSq S X Y X Y θ ≤ C := calc
    _ ≤ r^2 * (budget S X Y * θ^2) :=
      mul_le_mul_of_nonneg_left (distance_bound _ _ _ _) (sq_nonneg r)
    _ = budget S X Y * (r*θ)^2 := by ring
    _ ≤ budget S X Y := mul_le_of_le_one_right (budget_nonneg _ _ _) (pow_le_one₀ h₀ h₁)
    _ ≤ C := hc
  exact Real.exp_le_exp.mpr (by linarith only [h])

/-- The bound depends only on the weighted momentum budget. -/
theorem weight_lower (hr : 1 ≤ r) (hc : budget S X Y ≤ C) :
    reserve C / r ≤ weight S X Y r ^ 2 := by
  have hr' := zero_lt_one.trans_le hr
  have hd : 0 < 1/r := by positivity
  have hb : 1/r ≤ circumference := by
    have hs := Real.abs_sin_le_abs (x := Real.pi/2)
    rw [Real.sin_pi_div_two, abs_one, abs_of_pos (by positivity)] at hs
    unfold circumference
    linarith [one_div_le_one_div_of_le zero_lt_one hr]
  have he := integrand_cont S X Y X Y r
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hd.le
    (continuous_const (y := exp (-C/4)) |>.intervalIntegrable _ _)
    (he.intervalIntegrable _ _) (fun _ h => near_identity hr hc h)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h₁
  rw [weight_sq, ← intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable 0 (1/r)) (he.intervalIntegrable (1/r) circumference)]
  rw [reserve, show exp (-C/4) / circumference / r =
      (1/r * exp (-C/4)) / circumference by ring]
  apply div_le_div_of_nonneg_right _ circumference_pos.le
  exact le_add_of_le_of_nonneg h₁ (intervalIntegral.integral_nonneg hb
    fun _ _ => (Real.exp_pos _).le)

#print axioms budget_nonneg
#print axioms integrand_cont
#print axioms cross_pos
#print axioms weight_pos
#print axioms distance_bound
#print axioms near_identity
#print axioms weight_lower
end ADM.Gowdy.OrbitPack
