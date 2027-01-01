import TorusGravitonLevelBase

/-! # Uniform error budget for the logarithmic detector level -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


private theorem exp_neg_eight (n : ℕ) :
    Real.exp (-(8 * (n:ℝ)^5)) ≤ (1/2:ℝ)^n := by
  have h₁ : (n:ℝ) ≤ (n:ℝ)^5 := by
    by_cases hn : n = 0
    · simp [hn]
    have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ (5:ℕ))
  have h₂ : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (by linarith only [Real.add_one_le_exp 1])
  calc
    _ ≤ Real.exp ((n:ℝ) * (-1)) :=
      Real.exp_le_exp.mpr (by linarith only [h₁,Nat.cast_nonneg (α:=ℝ) n])
    _ = Real.exp (-1) ^ n := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ n

/-- Sharper bound prior to conversion to a geometric majorant. -/
theorem level_price_exp_of (n : ℕ) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ Real.exp (-(256 * (n:ℝ)^5))) :
    Real.exp (8 * (n:ℝ)^5) * h ^ ((1:ℝ) / 16) ≤ Real.exp (-(8 * (n:ℝ)^5)) := by
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hsmall
    (by norm_num : (0:ℝ) ≤ 1 / 16)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_mul,← Real.exp_add]
  congr 1
  ring

theorem level_price_of (n : ℕ) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ Real.exp (-(256 * (n:ℝ)^5))) :
    Real.exp (8 * (n:ℝ)^5) * h ^ ((1:ℝ) / 16) ≤ (1/2:ℝ)^n :=
  (level_price_exp_of n hh hsmall).trans (exp_neg_eight n)

private theorem eventually_unit :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1))]
    with h hh h1
  exact ⟨hh, h1.le⟩

/-- One budget controls all lower lattice levels simultaneously. -/
theorem level_price_uniform {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {n : ℕ}
    (hn : n ≤ level h) :
    Real.exp (8 * (n:ℝ)^5) * h ^ ((1:ℝ) / 16) ≤ (1/2:ℝ)^(level h) := by
  refine le_trans ?_ (level_price_of _ hh (level_range_exp hh h1).2)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh.le _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg n) (by exact_mod_cast hn : (n:ℝ) ≤ (level h:ℝ)) 5) (by norm_num))

theorem level_price : ∀ᶠ h : ℝ in 𝓝[>] 0,
    Real.exp (8 * (level h:ℝ)^5) * h ^ ((1:ℝ) / 16) ≤ (1/2:ℝ)^(level h) := by
  filter_upwards [eventually_unit] with h hh
  exact level_price_uniform hh.1 hh.2 le_rfl

/-- A geometric majorant for any polynomial readout cost at a fixed level. -/
theorem level_polynomial_of (m n : ℕ) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ Real.exp (-(256 * (n:ℝ)^5))) :
    (n:ℝ)^m / (Sample.resolution h:ℝ) ≤ (n:ℝ)^m * (1/2:ℝ)^n := by
  have he : h ≤ Real.exp (-(8 * (n:ℝ)^5)) := by
    refine hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((Sample.resolution_cost hh).trans
    (he.trans (exp_neg_eight n))) (by positivity)

private theorem level_geometric (m : ℕ) :
    Tendsto (fun h : ℝ => (level h:ℝ)^m * (1/2:ℝ)^(level h)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_pow_const_mul_const_pow_of_lt_one m (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp level_limit

theorem level_polynomial (m : ℕ) :
    Tendsto (fun h : ℝ => (level h:ℝ)^m / (Sample.resolution h:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun h => by positivity) ?_ (level_geometric m)
  filter_upwards [eventually_unit] with h hh
  exact level_polynomial_of _ _ hh.1 (level_range_exp hh.1 hh.2).2

/-- Polynomial amplifications also leave the price term vanishing. -/
theorem level_polynomial_price (m : ℕ) :
    Tendsto (fun h : ℝ => (level h:ℝ)^m *
      (Real.exp (8 * (level h:ℝ)^5) * h ^ ((1:ℝ) / 16))) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (level_geometric m)
  · filter_upwards [eventually_unit] with h hh
    have hp := hh.1
    positivity
  filter_upwards [level_price] with h hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem level_price_limit :
    Tendsto (fun h : ℝ => Real.exp (8 * (level h:ℝ)^5) * h ^ ((1:ℝ) / 16))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [pow_zero,one_mul] using level_polynomial_price 0

theorem level_resolution :
    Tendsto (fun h : ℝ => (1 + (4*(level h:ℝ)^5)^2) / (Sample.resolution h:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have e (h : ℝ) : (1 + (4*(level h:ℝ)^5)^2) / (Sample.resolution h:ℝ) =
      (level h:ℝ)^0 / (Sample.resolution h:ℝ) +
        (16:ℝ) * ((level h:ℝ)^10 / (Sample.resolution h:ℝ)) := by ring
  simp_rw [e]
  simpa only [mul_zero,add_zero] using ((level_polynomial 0).add
    ((level_polynomial 10).const_mul (16:ℝ)))

#print axioms level_price_exp_of
#print axioms level_price_of
#print axioms level_price_uniform
#print axioms level_price
#print axioms level_polynomial
#print axioms level_polynomial_price
#print axioms level_price_limit
#print axioms level_resolution

end ADM.Quantum.Osgood.Pair
