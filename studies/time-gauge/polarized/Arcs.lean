import Ends

/- **The average of a pole over a ring.** The function `1/(z - i t)` is averaged over the times `t = ρ cos θ`. The square of the result is `1/(z² + ρ²)`. So its imaginary part is small as long as the point stays inside of the ring. -/
namespace Arcs
open MeasureTheory Filter Topology Set
open scoped Real

/-- The sum over the ring. -/
noncomputable def arc (ρ : ℝ) (z : ℂ) : ℂ := ∫ θ in (0 : ℝ)..π, (z - ρ * Real.cos θ * Complex.I)⁻¹

theorem away {ρ θ : ℝ} {z : ℂ} : z.re ≤ ‖z - ρ * Real.cos θ * Complex.I‖ := by
  have := (le_abs_self _).trans (Complex.abs_re_le_norm (z - ρ * Real.cos θ * Complex.I))
  simpa using this

theorem nonzero {ρ θ : ℝ} {z : ℂ} (hz : 0 < z.re) : z - ρ * Real.cos θ * Complex.I ≠ 0 := norm_pos_iff.mp (hz.trans_le away)

theorem steady (ρ : ℝ) {z : ℂ} (hz : 0 < z.re) : Continuous fun θ : ℝ => (z - ρ * Real.cos θ * Complex.I)⁻¹ := by
  refine Continuous.inv₀ ?_ fun θ => nonzero hz
  have := Complex.continuous_ofReal.comp Real.continuous_cos
  exact continuous_const.sub ((continuous_const.mul this).mul continuous_const)

theorem arc_smooth (ρ : ℝ) : DifferentiableOn ℂ (arc ρ) {z | 0 < z.re} := fun z hz => by
  have hz : 0 < z.re := hz
  have near : ∀ w ∈ Metric.ball z (z.re / 2), z.re / 2 ≤ w.re := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := (abs_le.mp (Complex.abs_re_le_norm (w - z))).1
    rw [Complex.sub_re] at this
    linarith
  have pos : ∀ w ∈ Metric.ball z (z.re / 2), 0 < w.re := fun w hw => lt_of_lt_of_le (half_pos hz) (near w hw)
  have e : arc ρ = fun z => ∫ θ in Ioc 0 π, (z - ρ * Real.cos θ * Complex.I)⁻¹ := funext fun z => intervalIntegral.integral_of_le Real.pi_pos.le
  rw [e]
  refine (Ends.holo (F := fun z (θ : ℝ) => (z - ρ * Real.cos θ * Complex.I)⁻¹) (r := z.re / 2) (half_pos hz) (bound := fun _ => (z.re / 2)⁻¹) (integrable_const _) (fun w hw => (steady ρ (pos w hw)).aestronglyMeasurable) (Eventually.of_forall fun θ w hw => ?_) (Eventually.of_forall fun θ w hw => ?_)).differentiableWithinAt
  · exact ((differentiableAt_id.sub_const _).inv (nonzero (pos w hw))).differentiableWithinAt
  · rw [norm_inv]
    exact inv_anti₀ (half_pos hz) ((near w hw).trans away)

/-- The real average, by an antiderivative that is smooth on the whole ring. -/
theorem real_arc {k : ℝ} (k0 : 0 < k) : ∫ θ in (0 : ℝ)..π, k / (Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2) = π := by
  have pos : ∀ θ : ℝ, 0 < Real.cos θ ^ 2 + k * Real.sin θ ^ 2 := fun θ => by
    have := Real.sin_sq_add_cos_sq θ
    rcases le_total k 1 with h | h
    · nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.cos θ))]
    · nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.sin θ))]
  have pos2 : ∀ θ : ℝ, 0 < Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := fun θ => by
    have := Real.sin_sq_add_cos_sq θ
    by_cases s : Real.sin θ = 0
    · rw [s] at this ⊢
      nlinarith
    · have : 0 < k ^ 2 * Real.sin θ ^ 2 := by positivity
      nlinarith [sq_nonneg (Real.cos θ)]
  let Φ : ℝ → ℝ := fun θ => θ - Real.arctan ((1 - k) * (Real.sin θ * Real.cos θ) / (Real.cos θ ^ 2 + k * Real.sin θ ^ 2))
  have d : ∀ θ : ℝ, HasDerivAt Φ (k / (Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2)) θ := fun θ => by
    have s := Real.hasDerivAt_sin θ
    have c := Real.hasDerivAt_cos θ
    have n := (s.mul c).const_mul (1 - k)
    have m := (c.pow 2).add ((s.pow 2).const_mul k)
    have h := (hasDerivAt_id θ).sub ((n.div m (pos θ).ne').arctan)
    refine h.congr_deriv ?_
    have p1 := pos θ
    have p2 := pos2 θ
    have e := Real.sin_sq_add_cos_sq θ
    have p3 : (Real.cos θ ^ 2 + k * Real.sin θ ^ 2) ^ 2 + ((1 - k) * (Real.sin θ * Real.cos θ)) ^ 2 = Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2 := by linear_combination (Real.cos θ ^ 2 + k ^ 2 * Real.sin θ ^ 2) * e
    have join : ∀ {N M X : ℝ}, 0 < M → 1 / (1 + (N / M) ^ 2) * (X / M ^ 2) = X / (M ^ 2 + N ^ 2) := fun {N M X} hM => by
      have : 0 < M ^ 2 + N ^ 2 := by positivity
      field_simp
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    rw [join p1, p3, eq_div_iff p2.ne', sub_mul, div_mul_cancel₀ _ p2.ne']
    push_cast
    linear_combination (k - (1 - k) * (Real.cos θ ^ 2 - k * Real.sin θ ^ 2)) * e
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun θ _ => d θ) (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun θ => (pos2 θ).ne') _ _)
  rw [this]
  simp [Φ]

/-- The ring looks the same from the other side. -/
theorem arc_flip (ρ : ℝ) (z : ℂ) : arc (-ρ) z = arc ρ z := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun θ : ℝ => (z - ρ * Real.cos θ * Complex.I)⁻¹) π
  rw [sub_self, sub_zero] at this
  rw [arc, arc, ← this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_pi_sub, Complex.ofReal_neg]
  congr 1
  ring

/-- The average at a real point. -/
theorem arc_real {ρ x : ℝ} (x0 : 0 < x) : arc ρ x = ((π / √(x ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
  have hx : 0 < (x : ℂ).re := by simpa using x0
  have S0 : 0 < x ^ 2 + ρ ^ 2 := by positivity
  let S := √(x ^ 2 + ρ ^ 2)
  have s0 : 0 < S := Real.sqrt_pos.mpr S0
  have s2 : S ^ 2 = x ^ 2 + ρ ^ 2 := Real.sq_sqrt S0.le
  have flip : arc ρ x = ∫ θ in (0 : ℝ)..π, ((x : ℂ) + ρ * Real.cos θ * Complex.I)⁻¹ := by
    rw [← arc_flip, arc]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.ofReal_neg]
    congr 1
    ring
  have c2 : Continuous fun θ : ℝ => ((x : ℂ) + ρ * Real.cos θ * Complex.I)⁻¹ := by
    have := steady (-ρ) hx
    refine this.congr fun θ => ?_
    push_cast
    congr 1
    ring
  have two : arc ρ x + arc ρ x = ∫ θ in (0 : ℝ)..π, ((2 / S * ((x / S) / (Real.cos θ ^ 2 + (x / S) ^ 2 * Real.sin θ ^ 2)) : ℝ) : ℂ) := by
    nth_rw 2 [flip]
    rw [arc, ← intervalIntegral.integral_add ((steady ρ hx).intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have n1 : (x : ℂ) - ρ * Real.cos θ * Complex.I ≠ 0 := nonzero hx
    have n2 : (x : ℂ) + ρ * Real.cos θ * Complex.I ≠ 0 := by
      have := nonzero (ρ := -ρ) (θ := θ) hx
      push_cast at this
      intro e
      exact this (by rw [← e]; push_cast; ring)
    have p : 0 < x ^ 2 + (ρ * Real.cos θ) ^ 2 := by positivity
    have pc : ((x : ℂ) - ρ * Real.cos θ * Complex.I) * (x + ρ * Real.cos θ * Complex.I) = ((x ^ 2 + (ρ * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(ρ : ℂ) ^ 2 * Complex.cos θ ^ 2) * Complex.I_sq
    have r : 2 / S * ((x / S) / (Real.cos θ ^ 2 + (x / S) ^ 2 * Real.sin θ ^ 2)) = 2 * x / (x ^ 2 + (ρ * Real.cos θ) ^ 2) := by
      have e : S ^ 2 * Real.cos θ ^ 2 + x ^ 2 * Real.sin θ ^ 2 = x ^ 2 + (ρ * Real.cos θ) ^ 2 := by
        rw [s2]
        linear_combination x ^ 2 * Real.sin_sq_add_cos_sq θ
      have q : 0 < S ^ 2 * Real.cos θ ^ 2 + x ^ 2 * Real.sin θ ^ 2 := by rw [e]; exact p
      rw [← e]
      field_simp
    show (_ : ℂ)⁻¹ + (_ : ℂ)⁻¹ = _
    rw [r, inv_add_inv n1 n2, pc, Complex.ofReal_div]
    congr 1
    push_cast
    ring
  have val : arc ρ x + arc ρ x = ((2 / S * π : ℝ) : ℂ) := by
    rw [two, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, real_arc (by positivity)]
  have : arc ρ x = ((2 / S * π : ℝ) : ℂ) / 2 := by rw [← val]; ring
  rw [this]
  push_cast
  ring

/-- **The square of the average.** -/
theorem arc_square (ρ : ℝ) {z : ℂ} (hz : 0 < z.re) : arc ρ z ^ 2 * (z ^ 2 + ρ ^ 2) = π ^ 2 := by
  have o : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have an : AnalyticOnNhd ℂ (fun z => arc ρ z ^ 2 * (z ^ 2 + ρ ^ 2) - π ^ 2) {z | 0 < z.re} := (((((arc_smooth ρ).pow 2).mul ((differentiableOn_id.pow 2).add_const _)).sub_const _).analyticOnNhd o)
  have real : ∀ x : ℝ, 0 < x → arc ρ x ^ 2 * ((x : ℂ) ^ 2 + ρ ^ 2) - π ^ 2 = 0 := fun x x0 => by
    have S0 : 0 < x ^ 2 + ρ ^ 2 := by positivity
    have : (π / √(x ^ 2 + ρ ^ 2)) ^ 2 * (x ^ 2 + ρ ^ 2) - π ^ 2 = 0 := by
      rw [div_pow, Real.sq_sqrt S0.le]
      field_simp
      ring
    rw [arc_real x0]
    exact_mod_cast this
  have fr : ∃ᶠ w in 𝓝[≠] (1 : ℂ), arc ρ w ^ 2 * (w ^ 2 + ρ ^ 2) - π ^ 2 = 0 := by
    have t : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (1 + 0)).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1)
        rw [add_zero, Complex.ofReal_one] at this
        exact this
      · intro e
        have : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast (show ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 from e)
        have p : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact t.frequently (Frequently.of_forall fun n => real _ (by positivity))
  exact sub_eq_zero.mp (an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) fr hz)

theorem arc_right (ρ : ℝ) {z : ℂ} (hz : 0 < z.re) : 0 < (arc ρ z).re := by
  have i := (steady ρ hz).intervalIntegrable (μ := volume) 0 π
  have e : (arc ρ z).re = ∫ θ in (0 : ℝ)..π, ((z - ρ * Real.cos θ * Complex.I)⁻¹).re := (Complex.reCLM.intervalIntegral_comp_comm i).symm
  rw [e]
  refine intervalIntegral.intervalIntegral_pos_of_pos (by exact (Complex.continuous_re.comp (steady ρ hz)).intervalIntegrable _ _) (fun θ => ?_) Real.pi_pos
  rw [Complex.inv_re]
  refine div_pos ?_ (Complex.normSq_pos.mpr (nonzero hz))
  simpa using hz

#print axioms away
#print axioms nonzero
#print axioms steady
#print axioms arc_smooth
#print axioms real_arc
#print axioms arc_flip
#print axioms arc_real
#print axioms arc_square
#print axioms arc_right
end Arcs
