import Shells
import Weighty

/- **Heavy clocks at rest, solved exactly.** The clocks fill the space from the distance `ρ` outwards. One number `μ` sets their weight. The file gives the metric in closed form and proves that it solves Einstein's equations. The matter has a positive density, no pressure outwards, and a stress that is not larger than the density if the weight is moderate. So the theorem on time from heavy clocks has examples. In these spacetimes the weight of the clocks changes how one clock runs relative to another: the ratio of what they show falls strictly with the weight. The file `Told` takes this to the quantum theory. -/
namespace Standing
open Filter Topology MeasureTheory Set

section over
variable {ρ : ℝ} (ρ0 : 0 < ρ) {g g' : ℝ → ℝ}
include ρ0

/-- A smooth function that is zero around the origin can be divided by the distance. -/
theorem over_flows (c : Continuous g) (z : ∀ x, x < ρ → g x = 0) : Continuous fun x => g x / x := continuous_iff_continuousAt.mpr fun x => by
  rcases lt_or_ge x ρ with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy using by rw [z y hy, zero_div]
  · exact c.continuousAt.div continuousAt_id (ρ0.trans_le h).ne'

omit ρ0 in
theorem still_zero (d : ∀ x, HasDerivAt g (g' x) x) (z : ∀ x, x < ρ → g x = 0) : ∀ x, x < ρ → g' x = 0 := fun x h => by
  refine (d x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [gt_mem_nhds h] with y hy using z y hy

theorem over_moves (d : ∀ x, HasDerivAt g (g' x) x) (z : ∀ x, x < ρ → g x = 0) (x : ℝ) : HasDerivAt (fun x => g x / x) (g' x / x - g x / x / x) x := by
  rcases lt_or_ge x ρ with h | h
  · rw [z x h, still_zero d z x h]
    simp only [zero_div, sub_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy using by rw [z y hy, zero_div]
  · have x0 := (ρ0.trans_le h).ne'
    refine ((d x).fun_div (hasDerivAt_id x) x0).congr_deriv ?_
    simp only [id]
    field_simp
end over

/-- How much matter there is up to the distance `x`, for the weight `μ`. -/
noncomputable def s (μ ρ x : ℝ) : ℝ := μ * max 0 (x - ρ) ^ 3
noncomputable def s₁ (μ ρ x : ℝ) : ℝ := μ * (3 * max 0 (x - ρ) ^ 2)
noncomputable def s₂ (μ ρ x : ℝ) : ℝ := μ * (6 * max 0 (x - ρ))

section powers
variable (μ ρ : ℝ)

theorem square_moves (y : ℝ) : HasDerivAt (fun y : ℝ => max 0 y ^ 2) (2 * max 0 y) y := Stilled.square_moves y

theorem cube_moves (y : ℝ) : HasDerivAt (fun y : ℝ => max 0 y ^ 3) (3 * max 0 y ^ 2) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [gt_mem_nhds h] with z hz using by rw [max_eq_left (le_of_lt hz)]; norm_num
  · subst h
    have a : (fun y : ℝ => max 0 y ^ 3) = fun y => max 0 y ^ 2 * max 0 y := funext fun y => by ring
    rw [max_self, a, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self]
    norm_num
    refine Asymptotics.isLittleO_iff.mpr fun c c0 => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos c0)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have m0 : 0 ≤ max 0 h := le_max_left _ _
    have m1 : max 0 h ≤ |h| := max_le (abs_nonneg _) (le_abs_self _)
    have h1 := hh.trans_le (min_le_left _ _)
    have h2 := hh.trans_le (min_le_right _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc max 0 h ^ 2 * max 0 h ≤ |h| ^ 2 * |h| := mul_le_mul (pow_le_pow_left₀ m0 m1 2) m1 m0 (by positivity)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg h]) (abs_nonneg _)
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_pow 3 y).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [lt_mem_nhds h] with z hz using by rw [max_eq_right (le_of_lt hz)]

theorem s_moves (x : ℝ) : HasDerivAt (s μ ρ) (s₁ μ ρ x) x := by
  have h := (HasDerivAt.comp x (cube_moves (x - ρ)) ((hasDerivAt_id x).sub_const ρ)).const_mul μ
  exact h.congr_deriv (by rw [mul_one]; rfl)

theorem s₁_moves (x : ℝ) : HasDerivAt (s₁ μ ρ) (s₂ μ ρ x) x := by
  have h := ((HasDerivAt.comp x (square_moves (x - ρ)) ((hasDerivAt_id x).sub_const ρ)).const_mul 3).const_mul μ
  exact h.congr_deriv (by rw [s₂]; ring)

theorem s₂_flows : Continuous (s₂ μ ρ) := by unfold s₂; fun_prop

theorem s_flows : Continuous (s μ ρ) := by unfold s; fun_prop

theorem s₁_flows : Continuous (s₁ μ ρ) := by unfold s₁; fun_prop

variable {μ ρ}

theorem s_out {x : ℝ} (h : x < ρ) : s μ ρ x = 0 ∧ s₁ μ ρ x = 0 ∧ s₂ μ ρ x = 0 := by
  have : max 0 (x - ρ) = 0 := max_eq_left (by linarith)
  simp [s, s₁, s₂, this]

theorem s_pos (μ0 : 0 ≤ μ) (x : ℝ) : 0 ≤ s μ ρ x ∧ 0 ≤ s₁ μ ρ x := by
  have : 0 ≤ max 0 (x - ρ) := le_max_left _ _
  exact ⟨by unfold s; positivity, by unfold s₁; positivity⟩
end powers

/-- Minus two times the slope of the wave. -/
noncomputable def a (μ ρ x : ℝ) : ℝ := s μ ρ x / x
noncomputable def a₁ (μ ρ x : ℝ) : ℝ := s₁ μ ρ x / x - a μ ρ x / x
noncomputable def a₂ (μ ρ x : ℝ) : ℝ := (s₂ μ ρ x / x - s₁ μ ρ x / x / x) - (a₁ μ ρ x / x - a μ ρ x / x / x)

section slopes
variable {μ ρ : ℝ} (ρ0 : 0 < ρ)

theorem a_out {x : ℝ} (h : x < ρ) : a μ ρ x = 0 ∧ a₁ μ ρ x = 0 := by
  obtain ⟨h0, h1, -⟩ := s_out (μ := μ) h
  simp [a, a₁, h0, h1]

theorem a_pos (μ0 : 0 ≤ μ) {x : ℝ} (x0 : 0 ≤ x) : 0 ≤ a μ ρ x := div_nonneg (s_pos μ0 x).1 x0

include ρ0

theorem a_moves (x : ℝ) : HasDerivAt (a μ ρ) (a₁ μ ρ x) x := over_moves ρ0 (s_moves μ ρ) (fun _ h => (s_out h).1) x

theorem a_flows : Continuous (a μ ρ) := over_flows ρ0 (s_flows μ ρ) fun _ h => (s_out h).1

theorem a₁_flows : Continuous (a₁ μ ρ) := (over_flows ρ0 (s₁_flows μ ρ) fun _ h => (s_out h).2.1).sub (over_flows ρ0 (a_flows ρ0) fun _ h => (a_out h).1)

theorem a₁_moves (x : ℝ) : HasDerivAt (a₁ μ ρ) (a₂ μ ρ x) x :=
  (over_moves ρ0 (s₁_moves μ ρ) (fun _ h => (s_out h).2.1) x).fun_sub (over_moves ρ0 (a_moves ρ0) (fun _ h => (a_out h).1) x)

theorem a₂_flows : Continuous (a₂ μ ρ) := by
  have h1 := over_flows ρ0 (s₂_flows μ ρ) fun _ h => (s_out h).2.2
  have h2 := over_flows ρ0 (over_flows ρ0 (s₁_flows μ ρ) fun _ h => (s_out h).2.1) fun x h => by rw [(s_out h).2.1, zero_div]
  have h3 := over_flows ρ0 (a₁_flows (μ := μ) ρ0) fun _ h => (a_out h).2
  have h4 := over_flows ρ0 (over_flows ρ0 (a_flows (μ := μ) ρ0) fun _ h => (a_out h).1) fun x h => by rw [(a_out h).1, zero_div]
  exact (h1.sub h2).sub (h3.sub h4)
end slopes

/-- The height of the wave, zero at the mirror. -/
noncomputable def ψ (μ ρ R x : ℝ) : ℝ := ∫ y in x..R, a μ ρ y / 2

/-- The energy in the field outside. -/
noncomputable def G (μ ρ R x : ℝ) : ℝ := ∫ y in x..R, y * (a μ ρ y / 2) ^ 2

/-- The speed of light. -/
noncomputable def L (μ ρ R x : ℝ) : ℝ := Real.exp (-G μ ρ R 0) / (1 + s μ ρ x)

/-- The density of the rest mass. -/
noncomputable def e (μ ρ R x : ℝ) : ℝ := Real.exp (-G μ ρ R 0) * (s₁ μ ρ x / (1 + s μ ρ x) ^ 2) * Real.exp (G μ ρ R x + ψ μ ρ R x)

section fields
variable {μ ρ R : ℝ} (ρ0 : 0 < ρ)
include ρ0

theorem ψ_moves (x : ℝ) : HasDerivAt (ψ μ ρ R) (-(a μ ρ x / 2)) x := by
  have c : Continuous fun y => a μ ρ y / 2 := (a_flows ρ0).div_const 2
  exact intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem G_moves (x : ℝ) : HasDerivAt (G μ ρ R) (-(x * (a μ ρ x / 2) ^ 2)) x := by
  have c : Continuous fun y => y * (a μ ρ y / 2) ^ 2 := continuous_id.mul (((a_flows ρ0).div_const 2).pow 2)
  exact intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

omit ρ0 in
theorem s_one (μ0 : 0 ≤ μ) (x : ℝ) : 0 < 1 + s μ ρ x := by linarith [(s_pos (ρ := ρ) μ0 x).1]

omit ρ0 in
theorem L_moves (μ0 : 0 ≤ μ) (x : ℝ) : HasDerivAt (L μ ρ R) (-(e μ ρ R x * Real.exp (-G μ ρ R x - ψ μ ρ R x))) x := by
  have s1 := (s_one (ρ := ρ) μ0 x).ne'
  refine ((hasDerivAt_const x (Real.exp (-G μ ρ R 0))).fun_div ((s_moves μ ρ x).const_add 1) s1).congr_deriv ?_
  have h : Real.exp (G μ ρ R x + ψ μ ρ R x) * Real.exp (-G μ ρ R x - ψ μ ρ R x) = 1 := by rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  rw [e, mul_assoc, h]
  field_simp
  ring

omit ρ0 in
theorem L_pos (μ0 : 0 ≤ μ) (x : ℝ) : 0 < L μ ρ R x := div_pos (Real.exp_pos _) (s_one μ0 x)

/-- The law of the wave. -/
theorem law_moves (μ0 : 0 ≤ μ) (x : ℝ) : HasDerivAt (fun x => x * L μ ρ R x * -(a μ ρ x / 2)) (x * 0 - e μ ρ R x * Real.exp (-G μ ρ R x - ψ μ ρ R x) / 2) x := by
  have s1 := fun x => (s_one (ρ := ρ) μ0 x).ne'
  have f : (fun x => x * L μ ρ R x * -(a μ ρ x / 2)) = fun x => (L μ ρ R x - Real.exp (-G μ ρ R 0)) / 2 := funext fun x => by
    have sx := s1 x
    rcases eq_or_ne x 0 with h | h
    · subst h
      rw [L, (s_out ρ0).1]
      simp
    · rw [L, a]
      field_simp
      ring
  rw [f]
  refine (((L_moves μ0 x).sub_const _).div_const 2).congr_deriv ?_
  ring

/-- The change of the density. -/
noncomputable def e₁ (μ ρ R x : ℝ) : ℝ := Real.exp (-G μ ρ R 0) * ((s₂ μ ρ x * (1 + s μ ρ x) ^ 2 - s₁ μ ρ x * (2 * (1 + s μ ρ x) * s₁ μ ρ x)) / ((1 + s μ ρ x) ^ 2) ^ 2) * Real.exp (G μ ρ R x + ψ μ ρ R x)
  + Real.exp (-G μ ρ R 0) * (s₁ μ ρ x / (1 + s μ ρ x) ^ 2) * (Real.exp (G μ ρ R x + ψ μ ρ R x) * (-(x * (a μ ρ x / 2) ^ 2) + -(a μ ρ x / 2)))

theorem e_moves (μ0 : 0 ≤ μ) (x : ℝ) : HasDerivAt (e μ ρ R) (e₁ μ ρ R x) x := by
  have s1 := (s_one (ρ := ρ) μ0 x).ne'
  have p := ((s_moves μ ρ x).const_add 1).fun_pow 2
  have q := ((s₁_moves μ ρ x).fun_div p (pow_ne_zero 2 s1)).const_mul (Real.exp (-G μ ρ R 0))
  refine (q.fun_mul ((G_moves ρ0 x).fun_add (ψ_moves ρ0 x)).exp).congr_deriv ?_
  rw [e₁]
  push_cast
  ring

theorem e₁_flows (μ0 : 0 ≤ μ) : Continuous (e₁ μ ρ R) := by
  have g : Continuous (G μ ρ R) := continuous_iff_continuousAt.mpr fun x => (G_moves ρ0 x).continuousAt
  have h : Continuous (ψ μ ρ R) := continuous_iff_continuousAt.mpr fun x => (ψ_moves ρ0 x).continuousAt
  have c := s_flows μ ρ
  have c1 := s₁_flows μ ρ
  have c2 := s₂_flows μ ρ
  have ca := a_flows (μ := μ) ρ0
  have s1 := fun x => (s_one (ρ := ρ) μ0 x).ne'
  unfold e₁
  exact ((continuous_const.mul (((c2.mul ((continuous_const.add c).pow 2)).sub (c1.mul ((continuous_const.mul (continuous_const.add c)).mul c1))).div (((continuous_const.add c).pow 2).pow 2) fun x => pow_ne_zero 2 (pow_ne_zero 2 (s1 x)))).mul (Real.continuous_exp.comp (g.add h))).add
    ((continuous_const.mul (c1.div ((continuous_const.add c).pow 2) fun x => pow_ne_zero 2 (s1 x))).mul ((Real.continuous_exp.comp (g.add h)).mul (((continuous_id.mul ((ca.div_const 2).pow 2)).neg).add (ca.div_const 2).neg)))

omit ρ0 in
theorem e_pos (μ0 : 0 ≤ μ) (x : ℝ) : 0 ≤ e μ ρ R x := by
  have := (s_pos (ρ := ρ) μ0 x).2
  have := s_one (ρ := ρ) μ0 x
  unfold e
  positivity

omit ρ0 in
theorem e_out {x : ℝ} (h : x < ρ) : e μ ρ R x = 0 := by rw [e, (s_out h).2.1]; simp
end fields


section weather
variable {μ ρ R : ℝ} (ρ0 : 0 < ρ) (ρR : ρ ≤ R) (μ0 : 0 ≤ μ)
include ρ0 ρR μ0

/-- **The solution fulfils all conditions of the theorem on time from heavy clocks.** -/
theorem weather : ∃ E, Weighty.Weather R ρ E (e μ ρ R) (fun _ => ψ μ ρ R) (fun _ _ => 0) (fun _ => G μ ρ R) fun _ => L μ ρ R := by
  have R0 := ρ0.trans_le ρR
  have K : IsCompact (Icc 0 R) := isCompact_Icc
  have cψ : Continuous (ψ μ ρ R) := continuous_iff_continuousAt.mpr fun x => (ψ_moves ρ0 x).continuousAt
  have cL : Continuous (L μ ρ R) := continuous_iff_continuousAt.mpr fun x => (L_moves μ0 x).continuousAt
  have ce : Continuous (e μ ρ R) := continuous_iff_continuousAt.mpr fun x => (e_moves ρ0 μ0 x).continuousAt
  obtain ⟨E, hE⟩ := K.exists_bound_of_continuousOn ce.continuousOn
  obtain ⟨M₁, h1⟩ := K.exists_bound_of_continuousOn cψ.continuousOn
  obtain ⟨M₂, h2⟩ := K.exists_bound_of_continuousOn ((a_flows (μ := μ) ρ0).div_const 2).neg.continuousOn
  obtain ⟨M₃, h3⟩ := K.exists_bound_of_continuousOn ((a₁_flows (μ := μ) ρ0).div_const 2).neg.continuousOn
  obtain ⟨M₄, h4⟩ := K.exists_bound_of_continuousOn cL.continuousOn
  obtain ⟨M₅, h5⟩ := K.exists_bound_of_continuousOn ((a₂_flows (μ := μ) ρ0).div_const 2).neg.continuousOn
  obtain ⟨M₆, h6⟩ := K.exists_bound_of_continuousOn (e₁_flows (R := R) ρ0 μ0).continuousOn
  let M := |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|
  have m := fun x : ℝ => abs_nonneg x
  have b1 : M₁ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have b2 : M₂ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have b3 : M₃ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have b4 : M₄ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have b5 : M₅ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have b6 : M₆ ≤ M := (le_abs_self _).trans (by show _ ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; linarith [m M₁, m M₂, m M₃, m M₄, m M₅, m M₆])
  have M0 : 0 ≤ M := by show 0 ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| + |M₆|; positivity
  refine ⟨E, ρ0, ρR, fun Z => ⟨M, fun t _ => ⟨fun x => -(a μ ρ x / 2), fun x => -(a₁ μ ρ x / 2), fun _ => 0, fun _ => 0, ?_, fun r _ => ⟨?_, hasDerivAt_const _ _⟩⟩⟩, fun r _ => continuous_const, fun t => L_pos μ0 R, fun r h => e_out h⟩
  · refine ⟨fun r _ => (ψ_moves ρ0 r).hasDerivWithinAt, fun r _ => ((a_moves ρ0 r).div_const 2).fun_neg.hasDerivWithinAt, fun r _ => hasDerivWithinAt_const _ _ _, fun r _ => ((G_moves ρ0 r).congr_deriv (by ring)).hasDerivWithinAt, fun r _ => (L_moves μ0 r).hasDerivWithinAt, fun r _ => (law_moves ρ0 μ0 r).hasDerivWithinAt, ?_, ?_, ?_, fun r hr => ⟨e_pos μ0 r, (le_abs_self _).trans (hE r hr)⟩, fun r hr => ?_, fun r hr => ?_, fun r hr x hx => ⟨?_, ?_, ?_⟩⟩
    · simp [a]
    · rw [L, (s_out ρ0).1, add_zero, div_one]
    · exact ⟨intervalIntegral.integral_same, rfl, intervalIntegral.integral_same⟩
    · exact intervalIntegral.integral_nonneg hr.2 fun y hy => mul_nonneg (hr.1.trans hy.1) (sq_nonneg _)
    · exact ⟨(h1 r hr).trans b1, (h2 r hr).trans b2, (h3 r hr).trans b3, by rwa [abs_zero], by rwa [abs_zero], (h4 r hr).trans b4, by rwa [abs_zero]⟩
    · exact Refined.change (f := fun x => -(a₁ μ ρ x / 2)) (f' := fun x => -(a₂ μ ρ x / 2)) (fun y _ => ((a₁_moves ρ0 y).div_const 2).fun_neg.hasDerivWithinAt) (fun y hy => (h5 y hy).trans b5) hx hr
    · rw [sub_self, abs_zero]
      positivity
    · exact Refined.change (fun y _ => (e_moves ρ0 μ0 y).hasDerivWithinAt) (fun y hy => (h6 y hy).trans b6) hx hr
  · exact (hasDerivAt_const _ _).congr_deriv (mul_zero _).symm
end weather

/-! ### Einstein's equations -/
section einstein
open Lapse Burden Shells

/-- The slope of the logarithm of the rate, and its change. -/
noncomputable def q (μ ρ x : ℝ) : ℝ := x * (a μ ρ x / 2) ^ 2 + a μ ρ x / 2
noncomputable def q₁ (μ ρ x : ℝ) : ℝ := (a μ ρ x / 2) ^ 2 + x * (2 * (a μ ρ x / 2) * (a₁ μ ρ x / 2)) + a₁ μ ρ x / 2

/-- The metric: the logarithms of the lengths of the four steps. -/
noncomputable def metric (μ ρ R : ℝ) : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun _ r => -G μ ρ R r - ψ μ ρ R r, fun _ r => -G μ ρ R r - ψ μ ρ R r + (G μ ρ R 0 + Real.log (1 + s μ ρ r)), fun _ r => Real.log r - ψ μ ρ R r, fun _ r => ψ μ ρ R r]
noncomputable def metric₁ (μ ρ : ℝ) : Fin 4 → ℝ → ℝ → ℝ := ![fun _ r => q μ ρ r, fun _ r => q μ ρ r + s₁ μ ρ r / (1 + s μ ρ r), fun _ r => r⁻¹ + a μ ρ r / 2, fun _ r => -(a μ ρ r / 2)]
noncomputable def metric₂ (μ ρ : ℝ) : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun _ r => q₁ μ ρ r, fun _ r => q₁ μ ρ r + (s₂ μ ρ r * (1 + s μ ρ r) - s₁ μ ρ r * s₁ μ ρ r) / (1 + s μ ρ r) ^ 2, fun _ r => -(r ^ 2)⁻¹ + a₁ μ ρ r / 2, fun _ r => -(a₁ μ ρ r / 2)]

variable {μ ρ R : ℝ} (ρ0 : 0 < ρ) (μ0 : 0 ≤ μ)
include ρ0 μ0

theorem around : Around (metric μ ρ R) (fun _ _ _ => 0) (metric₁ μ ρ) (fun _ _ _ => 0) (fun _ _ _ => 0) (metric₂ μ ρ) := by
  have s1 := fun x => (s_one (ρ := ρ) μ0 x).ne'
  have d0 : ∀ r, HasDerivAt (fun r => -G μ ρ R r - ψ μ ρ R r) (q μ ρ r) r := fun r => ((G_moves ρ0 r).fun_neg.fun_sub (ψ_moves ρ0 r)).congr_deriv (by rw [q]; ring)
  have d1 : ∀ r, HasDerivAt (q μ ρ) (q₁ μ ρ r) r := fun r => by
    have h := (a_moves (μ := μ) ρ0 r).div_const 2
    refine (((hasDerivAt_id r).fun_mul (h.fun_pow 2)).fun_add h).congr_deriv ?_
    simp only [id, q₁]
    push_cast
    ring
  refine ⟨⟨fun i t r r0 => ?_, fun i t r r0 => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩, fun i t r r0 => ?_⟩, fun t r r0 => ?_⟩
  · fin_cases i
    · exact ⟨hasDerivAt_const _ _, d0 r⟩
    · exact ⟨hasDerivAt_const _ _, (d0 r).fun_add (((s_moves μ ρ r).const_add 1).log (s1 r) |>.const_add _)⟩
    · exact ⟨hasDerivAt_const _ _, ((Real.hasDerivAt_log r0.ne').fun_sub (ψ_moves ρ0 r)).congr_deriv (sub_neg_eq_add _ _)⟩
    · exact ⟨hasDerivAt_const _ _, ψ_moves ρ0 r⟩
  · fin_cases i
    · exact ⟨hasDerivAt_const _ _, d1 r⟩
    · exact ⟨hasDerivAt_const _ _, (d1 r).fun_add ((s₁_moves μ ρ r).fun_div ((s_moves μ ρ r).const_add 1) (s1 r))⟩
    · exact ⟨hasDerivAt_const _ _, (hasDerivAt_inv r0.ne').fun_add ((a_moves ρ0 r).div_const 2)⟩
    · exact ⟨hasDerivAt_const _ _, ((a_moves ρ0 r).div_const 2).fun_neg⟩
  · exact sub_add_cancel _ _

omit ρ0 in
theorem light_is (t r : ℝ) : light (metric μ ρ R) t r = L μ ρ R r := by
  show Real.exp ((-G μ ρ R r - ψ μ ρ R r) - (-G μ ρ R r - ψ μ ρ R r + (G μ ρ R 0 + Real.log (1 + s μ ρ r)))) = _
  rw [show (-G μ ρ R r - ψ μ ρ R r) - (-G μ ρ R r - ψ μ ρ R r + (G μ ρ R 0 + Real.log (1 + s μ ρ r))) = -G μ ρ R 0 - Real.log (1 + s μ ρ r) by ring, Real.exp_sub, Real.exp_log (s_one μ0 r), L]

/-- **The metric solves Einstein's equations.** The matter is at rest with the density `e`. It has no pressure outwards, its stress is the same around the axis and along it, and no energy flows. -/
theorem solves (t : ℝ) {r : ℝ} (r0 : 0 < r) : burden (metric μ ρ R) t r = e μ ρ R r ∧ pressure (metric μ ρ R) t r = 0 ∧ stress (metric μ ρ R) 2 t r = stress (metric μ ρ R) 3 t r ∧ einstein (plain (metric μ ρ R)) 0 1 ![t, r, 0, 0] = 0 := by
  have h := around (R := R) ρ0 μ0
  have g : gain (metric μ ρ R) (fun _ _ _ => 0) (fun _ _ _ => 0) t r = 0 := by rw [gain]; simp
  have rt : rate (metric μ ρ R) t r = Real.exp (-G μ ρ R r - ψ μ ρ R r) := rfl
  obtain ⟨h1, h2, h3⟩ := given h r0 (t := t) (e := e μ ρ R r) (by
    have f : (fun r => -(metric μ ρ R 0 t r + metric μ ρ R 3 t r)) = G μ ρ R := funext fun r => by
      show -((-G μ ρ R r - ψ μ ρ R r) + ψ μ ρ R r) = _
      ring
    rw [f]
    refine (G_moves ρ0 r).congr_deriv ?_
    show _ = -(r * ((0 / light (metric μ ρ R) t r) ^ 2 + (-(a μ ρ r / 2)) ^ 2))
    rw [zero_div]
    ring) (by
    rw [rt, funext (light_is (R := R) (ρ := ρ) μ0 t)]
    exact L_moves μ0 r) (by
    rw [g, rt]
    have f : (fun r => r * light (metric μ ρ R) t r * metric₁ μ ρ 3 t r) = fun x => x * L μ ρ R x * -(a μ ρ x / 2) := funext fun r => by rw [light_is μ0]; rfl
    rw [f]
    exact law_moves ρ0 μ0 r)
  exact ⟨h1, h2, h3, by rw [flow_is h r0]; ring⟩

omit ρ0 μ0 in
/-- **What holds matter at rest.** Without waves the stress around the axis is the density times the slope of the rate, times the distance. -/
theorem brace {A Q U : Fin 4 → ℝ → ℝ → ℝ} (h : Around A (fun _ _ _ => 0) Q (fun _ _ _ => 0) (fun _ _ _ => 0) U) {t : ℝ} (p0 : ∀ r, 0 < r → pressure A t r = 0) {r : ℝ} (r0 : 0 < r) (same : stress A 2 t r = stress A 3 t r) : stress A 2 t r = r * Q 0 t r * density A t r := by
  have e2 := round h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
  obtain ⟨-, k, -, -⟩ := area_two h r0 (t := t)
  have k' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  have w := wave h r0 (t := t)
  rw [same, sub_self] at w
  have x1 := (Real.exp_pos (-(2 * A 1 t r))).ne'
  have r1 := r0.ne'
  have b : ∀ x, 0 < x → Q 0 t x + Q 3 t x = x * Q 3 t x ^ 2 := fun x x0 => by
    have c := ((h.first 0 t x x0).2.fun_add (h.first 3 t x x0).2).unique (sweep_grows h x0 (p0 x x0))
    rw [c, Burden.swing]
    ring
  have w' : U 3 t r = -(Q 3 t r / r) - (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r)) := by
    have : Real.exp (-(2 * A 1 t r)) * (U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r))) = 0 := by linear_combination -w / 2
    have := (mul_eq_zero.mp this).resolve_left x1
    linear_combination this
  have u0 : U 0 t r + U 3 t r = Q 3 t r ^ 2 + r * (2 * Q 3 t r * U 3 t r) := by
    have a := (h.space 0 t r r0).2.fun_add (h.space 3 t r r0).2
    refine a.unique (((hasDerivAt_id r).fun_mul ((h.space 3 t r r0).2.fun_pow 2)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_)
    · filter_upwards [lt_mem_nhds r0] with x hx using b x hx
    · simp only [id]
      push_cast
      ring
  have u0' : U 0 t r = Q 3 t r ^ 2 + r * (2 * Q 3 t r * U 3 t r) - U 3 t r := by linarith
  have q0 : Q 0 t r = r * Q 3 t r ^ 2 - Q 3 t r := by linarith [b r r0]
  have x2 : Real.exp (2 * A 2 t r - 2 * A 1 t r) * Real.exp (-(2 * A 2 t r)) = Real.exp (-(2 * A 1 t r)) := by rw [← Real.exp_add]; congr 1; ring
  rw [stress, e2, density_is h r0, k', u0', w', q0]
  simp only [add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [mul_right_comm, x2]
  field_simp
  ring

/-- **The matter is ordinary matter** as long as there is not too much of it: the density is not negative, and the stress is at most the density. -/
theorem ordinary (t : ℝ) {r : ℝ} (r0 : 0 < r) (few : s μ ρ r ≤ 6 / 5) : 0 ≤ density (metric μ ρ R) t r ∧ 0 ≤ stress (metric μ ρ R) 2 t r ∧ stress (metric μ ρ R) 2 t r ≤ density (metric μ ρ R) t r := by
  obtain ⟨b, -, same, -⟩ := solves (R := R) ρ0 μ0 t r0
  have d : 0 ≤ density (metric μ ρ R) t r := by
    rw [burden] at b
    have h := e_pos (ρ := ρ) (R := R) μ0 r
    rw [← b] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos r0 (Real.exp_pos _))
  have k := brace (around (R := R) ρ0 μ0) (t := t) (fun x x0 => (solves (R := R) ρ0 μ0 t x0).2.1) r0 same
  have c : r * metric₁ μ ρ 0 t r = s μ ρ r ^ 2 / 4 + s μ ρ r / 2 := by
    show r * (r * (s μ ρ r / r / 2) ^ 2 + s μ ρ r / r / 2) = _
    field_simp
    ring
  have s0 := (s_pos (ρ := ρ) μ0 r).1
  rw [k, c]
  refine ⟨d, mul_nonneg (by positivity) d, mul_le_of_le_one_left d (by nlinarith)⟩
end einstein

/-! ### What the weight does to the rates -/
section rates
variable {μ ρ R : ℝ} (ρ0 : 0 < ρ)
include ρ0

/-- How much slower a clock at `x` runs than one at `y`, on the scale of logarithms. -/
noncomputable def drag (μ ρ x y : ℝ) : ℝ := ∫ z in x..y, (z * (a μ ρ z / 2) ^ 2 + a μ ρ z / 2)

theorem drag_flows : Continuous fun z => z * (a μ ρ z / 2) ^ 2 + a μ ρ z / 2 := (continuous_id.mul (((a_flows ρ0).div_const 2).pow 2)).add ((a_flows ρ0).div_const 2)

/-- **The ratio of two rates** depends on the matter only. -/
theorem ratio (x y t : ℝ) : Weighty.rate (fun _ => ψ μ ρ R) (fun _ => G μ ρ R) x t = Real.exp (-drag μ ρ x y) * Weighty.rate (fun _ => ψ μ ρ R) (fun _ => G μ ρ R) y t := by
  have c1 : Continuous fun y => y * (a μ ρ y / 2) ^ 2 := continuous_id.mul (((a_flows ρ0).div_const 2).pow 2)
  have c2 : Continuous fun y => a μ ρ y / 2 := (a_flows ρ0).div_const 2
  have g : G μ ρ R x = (∫ z in x..y, z * (a μ ρ z / 2) ^ 2) + G μ ρ R y := (intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable _ _) (c1.intervalIntegrable _ _)).symm
  have h : ψ μ ρ R x = (∫ z in x..y, a μ ρ z / 2) + ψ μ ρ R y := (intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable _ _) (c2.intervalIntegrable _ _)).symm
  rw [Weighty.rate, Weighty.rate, ← Real.exp_add, drag, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), g, h]
  congr 1
  ring

omit ρ0 in
/-- Without weight all clocks run at the same rate. -/
theorem weightless (x y : ℝ) : drag 0 ρ x y = 0 := by simp [drag, a, s]

/-- **More weight, slower clocks inside.** The clock closer to the axis falls behind the other one, and strictly more so for a larger weight. -/
theorem heavier {μ' x y : ℝ} (μ0 : 0 ≤ μ) (more : μ < μ') (x0 : 0 ≤ x) (xy : x < y) (yρ : ρ < y) : drag μ ρ x y < drag μ' ρ x y := by
  have k : ∀ z, 0 ≤ z → a μ ρ z ≤ a μ' ρ z := fun z z0 => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right more.le (pow_nonneg (le_max_left _ _) 3)) z0
  have y0 : 0 < y := x0.trans_lt xy
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt xy (drag_flows ρ0).continuousOn (drag_flows ρ0).continuousOn (fun z hz => ?_) ⟨y, right_mem_Icc.mpr xy.le, ?_⟩
  · have z0 : 0 ≤ z := x0.trans hz.1.le
    have a0 := a_pos (ρ := ρ) μ0 z0
    have b := k z z0
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) z0) (by linarith)
  · have a0 := a_pos (ρ := ρ) μ0 y0.le
    have b : a μ ρ y < a μ' ρ y := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right more (pow_pos (lt_max_of_lt_right (by linarith)) 3)) y0
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) y0.le) (by linarith)
end rates

#print axioms over_flows
#print axioms still_zero
#print axioms over_moves
#print axioms square_moves
#print axioms cube_moves
#print axioms s_moves
#print axioms s₁_moves
#print axioms s₂_flows
#print axioms s_flows
#print axioms s₁_flows
#print axioms s_out
#print axioms s_pos
#print axioms a_out
#print axioms a_pos
#print axioms a_moves
#print axioms a_flows
#print axioms a₁_flows
#print axioms a₁_moves
#print axioms a₂_flows
#print axioms ψ_moves
#print axioms G_moves
#print axioms s_one
#print axioms L_moves
#print axioms L_pos
#print axioms law_moves
#print axioms e_moves
#print axioms e₁_flows
#print axioms e_pos
#print axioms e_out
#print axioms weather
#print axioms around
#print axioms light_is
#print axioms solves
#print axioms brace
#print axioms ordinary
#print axioms drag_flows
#print axioms ratio
#print axioms weightless
#print axioms heavier
end Standing
