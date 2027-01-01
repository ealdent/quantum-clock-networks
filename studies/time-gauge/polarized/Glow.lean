import Outwards
import Arcs

/- **Light at large distances.** Two events are given, and the geometry at both is seen through the same haze. In empty space the two geometries commute on average, up to a small rest, if no light can go from one event to the other. The rest is the width of the haze divided by the square of the distance from the cone of light, times a number. If light can go from one to the other, they do not commute, and what is left does not go away for a narrow haze. -/
namespace Glow
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Cuts Haze Grain Grasp Averages Torn Rim Veil Observe Events Outwards Arcs
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Real

variable {ρ m η : ℝ}

/-- Two numbers from the square of the average. -/
theorem root (ρ : ℝ) {z : ℂ} (hz : 0 < z.re) : ∃ w : ℂ, 0 < w.re ∧ w ^ 2 = z ^ 2 + ρ ^ 2 ∧ (π : ℂ)⁻¹ * arc ρ z = w⁻¹ := by
  have p0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have a := arc_right ρ hz
  have a0 : arc ρ z ≠ 0 := fun e => by rw [e, Complex.zero_re] at a; exact lt_irrefl _ a
  refine ⟨π / arc ρ z, ?_, ?_, ?_⟩
  · rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos Real.pi_pos a) (Complex.normSq_pos.mpr a0)
  · rw [div_pow, ← arc_square ρ hz]
    field_simp
  · rw [inv_div]
    field_simp

/-- **Inside of the ring the imaginary part is small.** -/
theorem arc_small (e0 : 0 < η) (r0 : 0 < ρ) (mr : m < ρ) {u : ℝ} (hu : |u| ≤ m) : |((π : ℂ)⁻¹ * arc ρ (η + u * Complex.I)).im| ≤ η * m / ((ρ ^ 2 - m ^ 2) * √(ρ ^ 2 - m ^ 2)) := by
  have hz : 0 < (η + u * Complex.I : ℂ).re := by simpa using e0
  obtain ⟨w, w0, sq, e⟩ := root ρ hz
  have m0 : 0 ≤ m := (abs_nonneg u).trans hu
  have D0 : 0 < ρ ^ 2 - m ^ 2 := by nlinarith
  have re : w.re ^ 2 - w.im ^ 2 = η ^ 2 - u ^ 2 + ρ ^ 2 := by
    have := congrArg Complex.re sq
    simp [pow_two] at this
    nlinarith
  have im : w.re * w.im = η * u := by
    have := congrArg Complex.im sq
    simp [pow_two] at this
    linarith
  have u2 : u ^ 2 ≤ m ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have big : ρ ^ 2 - m ^ 2 ≤ w.re ^ 2 := by nlinarith [sq_nonneg w.im, sq_nonneg η]
  have big' : √(ρ ^ 2 - m ^ 2) ≤ w.re := (Real.sqrt_le_sqrt big).trans (Real.sqrt_sq w0.le).le
  have s0 := Real.sqrt_pos.mpr D0
  have low : ρ ^ 2 - m ^ 2 ≤ Complex.normSq w := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg w.im]
  rw [e, Complex.inv_im, abs_div, abs_neg, abs_of_pos (D0.trans_le low), div_le_div_iff₀ (D0.trans_le low) (by positivity)]
  have t : |w.im| * √(ρ ^ 2 - m ^ 2) ≤ η * m := by
    calc _ ≤ |w.im| * w.re := mul_le_mul_of_nonneg_left big' (abs_nonneg _)
      _ = |w.re * w.im| := by rw [abs_mul, abs_of_pos w0, mul_comm]
      _ = η * |u| := by rw [im, abs_mul, abs_of_pos e0]
      _ ≤ η * m := mul_le_mul_of_nonneg_left hu e0.le
  calc |w.im| * ((ρ ^ 2 - m ^ 2) * √(ρ ^ 2 - m ^ 2)) = (|w.im| * √(ρ ^ 2 - m ^ 2)) * (ρ ^ 2 - m ^ 2) := by ring
    _ ≤ η * m * Complex.normSq w := mul_le_mul t low D0.le (by positivity)

/-- **Outside of the ring it is not small**, however narrow the haze. -/
theorem arc_large (e0 : 0 < η) {u : ℝ} (u0 : 0 < u) (hu : ρ ^ 2 + η ^ 2 ≤ u ^ 2) : ((π : ℂ)⁻¹ * arc ρ (η + u * Complex.I)).im ≤ -(1 / (2 * u)) := by
  have hz : 0 < (η + u * Complex.I : ℂ).re := by simpa using e0
  obtain ⟨w, w0, sq, e⟩ := root ρ hz
  have re : w.re ^ 2 - w.im ^ 2 = η ^ 2 - u ^ 2 + ρ ^ 2 := by
    have := congrArg Complex.re sq
    simp [pow_two] at this
    nlinarith
  have im : w.re * w.im = η * u := by
    have := congrArg Complex.im sq
    simp [pow_two] at this
    linarith
  have i0 : 0 < w.im := (mul_pos_iff_of_pos_left w0).mp (by rw [im]; positivity)
  have n0 : 0 < Complex.normSq w := Complex.normSq_pos.mpr fun e => by rw [e, Complex.zero_re] at w0; exact lt_irrefl _ w0
  have le : w.re ≤ w.im := abs_le_of_sq_le_sq' (by nlinarith) i0.le |>.2
  have up : w.im ≤ u := by
    by_contra n
    have lt := not_le.mp n
    have s : u ^ 2 < w.im ^ 2 := pow_lt_pow_left₀ lt u0.le two_ne_zero
    have q : w.im ^ 2 * (w.im ^ 2 - u ^ 2 + (η ^ 2 + ρ ^ 2)) = η ^ 2 * u ^ 2 := by
      rw [show w.im ^ 2 - u ^ 2 + (η ^ 2 + ρ ^ 2) = w.re ^ 2 by linarith, ← mul_pow, ← mul_pow, ← im]
      ring
    nlinarith [mul_pos (sub_pos.mpr s) (sub_pos.mpr s), mul_nonneg (sq_nonneg ρ) (sq_nonneg w.im), mul_pos (sub_pos.mpr s) (pow_pos e0 2), mul_nonneg (sub_pos.mpr s).le (sq_nonneg u)]
  rw [e, Complex.inv_im, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) n0, Complex.normSq_apply]
  nlinarith

/-- The weight of an event and a function with complex values. -/
theorem rim_averageC (r0 : 0 < ρ) (τ : ℝ) {h : ℝ → ℂ} (hc : Continuous h) {C : ℝ} (hC : ∀ t, ‖h t‖ ≤ C) : ∫ t, (rim ρ τ t : ℂ) * h t = (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, h (τ - ρ * Real.cos θ) := by
  have i1 : Integrable fun t => (rim ρ τ t : ℂ) * h t := by
    refine ((rim_integrable r0 τ).norm.mul_const C).mono' ((rim_integrable r0 τ).ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
  have i2 : IntervalIntegrable (fun θ : ℝ => h (τ - ρ * Real.cos θ)) volume 0 π := (hc.comp (by fun_prop)).intervalIntegrable _ _
  have r := rim_average r0 τ (Complex.continuous_re.comp hc)
  have i := rim_average r0 τ (Complex.continuous_im.comp hc)
  have pr : ∀ x : ℂ, ((π : ℂ)⁻¹ * x).re = π⁻¹ * x.re ∧ ((π : ℂ)⁻¹ * x).im = π⁻¹ * x.im := fun x => by
    rw [← Complex.ofReal_inv]
    exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  refine Complex.ext ?_ ?_
  · rw [(pr _).1]
    refine (Complex.reCLM.integral_comp_comm i1).symm.trans ((integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (r.trans (congrArg _ (Complex.reCLM.intervalIntegral_comp_comm i2))))
    exact Complex.re_ofReal_mul _ _
  · rw [(pr _).2]
    refine (Complex.imCLM.integral_comp_comm i1).symm.trans ((integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (i.trans (congrArg _ (Complex.imCLM.intervalIntegral_comp_comm i2))))
    exact Complex.im_ofReal_mul _ _

/-- What the event sees of a pole at the instant `c`. -/
theorem rim_pole (r0 : 0 < ρ) (τ c : ℝ) (e0 : 0 < η) : ∫ t, (rim ρ τ t : ℂ) * ((η : ℂ) + (c - t : ℝ) * Complex.I)⁻¹ = (π : ℂ)⁻¹ * arc ρ (η + (c - τ : ℝ) * Complex.I) := by
  have re : ∀ t : ℝ, η ≤ ‖(η : ℂ) + (c - t : ℝ) * Complex.I‖ := fun t => by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm ((η : ℂ) + (c - t : ℝ) * Complex.I))
    simpa using this
  rw [rim_averageC r0 τ (h := fun t => ((η : ℂ) + (c - t : ℝ) * Complex.I)⁻¹) (Continuous.inv₀ (by fun_prop) fun t => norm_pos_iff.mp (e0.trans_le (re t))) (C := η⁻¹) (fun t => by rw [norm_inv]; exact inv_anti₀ e0 (re t)), ← arc_flip, arc]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show ((η : ℂ) + (c - (τ - ρ * Real.cos θ) : ℝ) * Complex.I)⁻¹ = _
  congr 1
  push_cast
  ring

variable {ε ρ₁ ρ₂ : ℝ}

/-- The geometry at an event, applied to empty space. -/
noncomputable def scene (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) : Space := geometry e r0 τ a b (calm (mid ε))

theorem ripple_right (e : 1 / 2 < ε) (c : ℝ) : 1 / 2 < ((ε : ℂ) - c * Complex.I).re := by simpa using e

theorem ripple_continuous (e : 1 / 2 < ε) (a b : Bool) : Continuous fun c : ℝ => lone a b (ε - c * Complex.I) := (lone_continuous a b).comp_continuous (by fun_prop) (ripple_right e)

theorem ripple_bounded (e : 1 / 2 < ε) (a b : Bool) (c : ℝ) : ‖lone a b (ε - c * Complex.I)‖ ≤ 1 + 1 / (2 * (ε - 1 / 2)) := lone_bounded a b (by linarith) (by simp)

theorem ripple_integrable (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (y : Space) : Integrable fun c : ℝ => (rim ρ τ c : ℂ) * ⟪y, lone a b (ε - c * Complex.I)⟫_ℂ := by
  refine ((rim_integrable r0 τ).norm.mul_const (‖y‖ * (1 + 1 / (2 * (ε - 1 / 2))))).mono' ((rim_integrable r0 τ).ofReal.aestronglyMeasurable.mul (continuous_const.inner (ripple_continuous e a b)).aestronglyMeasurable) (Eventually.of_forall fun c => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ripple_bounded e a b c) (norm_nonneg _))) (norm_nonneg _)

/-- **The geometry at an event makes a ring of waves**: one wave for each instant on the axis, with the weight of the event. -/
theorem scene_ring (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (y : Space) : ⟪y, scene e r0 τ a b⟫_ℂ = ∫ c, (rim ρ τ c : ℂ) * ⟪y, lone a b (ε - c * Complex.I)⟫_ℂ := by
  let B : Space → ℂ := fun y => ∫ c, (rim ρ τ c : ℂ) * ⟪y, lone a b (ε - c * Complex.I)⟫_ℂ
  have K0 : 0 ≤ 1 + 1 / (2 * (ε - 1 / 2)) := (norm_nonneg _).trans (ripple_bounded e a b 0)
  have cont : Continuous B := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨1 + 1 / (2 * (ε - 1 / 2)), K0⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub (ripple_integrable e r0 τ a b x) (ripple_integrable e r0 τ a b y)]
    simp only [← mul_sub, ← inner_sub_left]
    refine (norm_integral_le_of_norm_le ((rim_integrable r0 τ).mul_const (‖x - y‖ * (1 + 1 / (2 * (ε - 1 / 2))))) (Eventually.of_forall fun c => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rim_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ripple_bounded e a b c) (norm_nonneg _))) (rim_nonneg _ _ _)
    · rw [integral_mul_const, rim_total r0, one_mul, mul_comm]
      rfl
  have f : (fun y => ⟪y, scene e r0 τ a b⟫_ℂ) = B := among_dense.equalizer (by fun_prop) cont (funext fun v => by
    show ⟪among v, geometry e r0 τ a b (calm (mid ε))⟫_ℂ = _
    rw [geometry_inner]
    exact veil_empty (rim_integrable r0 τ) e a b v)
  exact congrFun f y

/-- What the event sees of one wave of the ring. -/
theorem scene_wave (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (c : ℝ) : ⟪lone a b (ε - c * Complex.I), scene e r0 τ a b⟫_ℂ =
    if a = b then 1 + (π : ℂ)⁻¹ * arc ρ ((2 * ε - 1 : ℝ) + (c - τ : ℝ) * Complex.I)
    else ((π : ℂ)⁻¹ * arc ρ ((2 * ε - 1 : ℝ) + (c - τ : ℝ) * Complex.I) + (π : ℂ)⁻¹ * arc ρ ((2 * ε + 1 : ℝ) + (c - τ : ℝ) * Complex.I)) / 2 := by
  have e1 : 0 < 2 * ε - 1 := by linarith
  have e2 : 0 < 2 * ε + 1 := by linarith
  have ne : ∀ {η : ℝ}, 0 < η → ∀ t : ℝ, (η : ℂ) + (c - t : ℝ) * Complex.I ≠ 0 := fun h t e => by
    have := congrArg Complex.re e
    simp at this
    linarith
  have small : ∀ {η : ℝ}, 0 < η → Integrable fun t : ℝ => (rim ρ τ t : ℂ) * ((η : ℂ) + (c - t : ℝ) * Complex.I)⁻¹ := fun {η} h => by
    refine ((rim_integrable r0 τ).norm.mul_const η⁻¹).mono' ((rim_integrable r0 τ).ofReal.aestronglyMeasurable.mul (Continuous.inv₀ (by fun_prop) (ne h)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, norm_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ h ?_) (norm_nonneg _)
    have := (le_abs_self _).trans (Complex.abs_re_le_norm ((η : ℂ) + (c - t : ℝ) * Complex.I))
    simpa using this
  have s : ∀ t : ℝ, conj ((ε : ℂ) - c * Complex.I) + (ε - t * Complex.I) = (2 * ε : ℝ) + (c - t : ℝ) * Complex.I := fun t => by
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have k1 : ∀ t : ℝ, ((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I - 1 = (2 * ε - 1 : ℝ) + (c - t : ℝ) * Complex.I := fun t => by push_cast; ring
  have k2 : ∀ t : ℝ, ((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I + 1 = (2 * ε + 1 : ℝ) + (c - t : ℝ) * Complex.I := fun t => by push_cast; ring
  rw [scene_ring, ← rim_pole r0 τ c e1, ← rim_pole r0 τ c e2]
  simp only [lone_inner a b (ripple_right e _) (ripple_right e _), s]
  by_cases ab : a = b
  · simp only [if_pos ab]
    have one : (1 : ℂ) = ∫ t, (rim ρ τ t : ℂ) := by rw [show ∫ t, (rim ρ τ t : ℂ) = ((∫ t, rim ρ τ t : ℝ) : ℂ) from integral_ofReal, rim_total r0, Complex.ofReal_one]
    refine Eq.trans ?_ ((integral_add (f := fun t => (rim ρ τ t : ℂ)) (rim_integrable r0 τ).ofReal (small e1)).trans (congrArg (· + _) one.symm))
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have n := ne e1 t
    show (rim ρ τ t : ℂ) * ((((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I) / (((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I - 1)) = _
    rw [k1, show ((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I = ((2 * ε - 1 : ℝ) + (c - t : ℝ) * Complex.I) + 1 by rw [← k1]; ring, add_div, div_self n, one_div, mul_add, mul_one]
  · simp only [if_neg ab]
    rw [← integral_add (small e1) (small e2), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have n1 := ne e1 t
    have n2 := ne e2 t
    show (rim ρ τ t : ℂ) * ((((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I) / ((((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I) ^ 2 - 1)) = _
    beta_reduce
    rw [← k1] at n1 ⊢
    rw [← k2] at n2 ⊢
    generalize ((2 * ε : ℝ) : ℂ) + (c - t : ℝ) * Complex.I = s at n1 n2 ⊢
    have n3 : s ^ 2 - 1 ≠ 0 := by rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]; exact mul_ne_zero n1 n2
    field_simp
    ring

/-- **The commutator of the geometry at two events**, on average in empty space. -/
noncomputable def split (e : 1 / 2 < ε) (r1 : 0 < ρ₁) (r2 : 0 < ρ₂) (τ₁ τ₂ : ℝ) (a b : Bool) : ℂ := ⟪scene e r1 τ₁ a b, scene e r2 τ₂ a b⟫_ℂ - ⟪scene e r2 τ₂ a b, scene e r1 τ₁ a b⟫_ℂ

/-- It is the average of the imaginary part over the second ring. -/
theorem split_eq (e : 1 / 2 < ε) (r1 : 0 < ρ₁) (r2 : 0 < ρ₂) (τ₁ τ₂ : ℝ) (a b : Bool) : ‖split e r1 r2 τ₁ τ₂ a b‖ = 2 * |∫ c, rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im| := by
  have h : ∀ z : ℂ, ‖z - conj z‖ = 2 * |z.im| := fun z => by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [split, ← inner_conj_symm (scene e r2 τ₂ a b), h, scene_ring e r2 τ₂ a b]
  have i := ripple_integrable e r2 τ₂ a b (scene e r1 τ₁ a b)
  have : (∫ c, (rim ρ₂ τ₂ c : ℂ) * ⟪scene e r1 τ₁ a b, lone a b (ε - c * Complex.I)⟫_ℂ).im = -∫ c, rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im := by
    refine (Complex.imCLM.integral_comp_comm i).symm.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    show ((rim ρ₂ τ₂ c : ℂ) * ⟪scene e r1 τ₁ a b, lone a b (ε - c * Complex.I)⟫_ℂ).im = _
    rw [Complex.im_ofReal_mul, ← inner_conj_symm, Complex.conj_im, mul_neg]
  rw [this, abs_neg]

theorem scene_im (e : 1 / 2 < ε) (r0 : 0 < ρ) (τ : ℝ) (a b : Bool) (c : ℝ) : (⟪lone a b (ε - c * Complex.I), scene e r0 τ a b⟫_ℂ).im =
    if a = b then ((π : ℂ)⁻¹ * arc ρ ((2 * ε - 1 : ℝ) + (c - τ : ℝ) * Complex.I)).im
    else (((π : ℂ)⁻¹ * arc ρ ((2 * ε - 1 : ℝ) + (c - τ : ℝ) * Complex.I)).im + ((π : ℂ)⁻¹ * arc ρ ((2 * ε + 1 : ℝ) + (c - τ : ℝ) * Complex.I)).im) / 2 := by
  rw [scene_wave]
  split_ifs
  · rw [Complex.add_im, Complex.one_im, zero_add]
  · rw [show ∀ z : ℂ, z / 2 = ((1 / 2 : ℝ) : ℂ) * z from fun z => by push_cast; ring, Complex.im_ofReal_mul, Complex.add_im]
    ring

/-- **Outside of the cone of light almost nothing is left.** Let the events be so far apart that no light goes from one to the other: the difference of the distances `ρ₁ - ρ₂` is larger than the difference of the times. Let `m = |τ₁ - τ₂| + ρ₂`, so that `m < ρ₁`. Then the commutator is at most `4 ε m / (ρ₁² - m²)^(3/2)`. -/
theorem dark (e : 1 / 2 < ε) (r1 : 0 < ρ₁) (r2 : 0 < ρ₂) {τ₁ τ₂ : ℝ} (far : |τ₁ - τ₂| < ρ₁ - ρ₂) (a b : Bool) :
    ‖split e r1 r2 τ₁ τ₂ a b‖ ≤ 4 * ε * (|τ₁ - τ₂| + ρ₂) / ((ρ₁ ^ 2 - (|τ₁ - τ₂| + ρ₂) ^ 2) * √(ρ₁ ^ 2 - (|τ₁ - τ₂| + ρ₂) ^ 2)) := by
  let m := |τ₁ - τ₂| + ρ₂
  have mr : m < ρ₁ := by simp only [m]; linarith
  have m0 : 0 < m := add_pos_of_nonneg_of_pos (abs_nonneg _) r2
  have D0 : 0 < ρ₁ ^ 2 - m ^ 2 := by nlinarith
  let Q := (ρ₁ ^ 2 - m ^ 2) * √(ρ₁ ^ 2 - m ^ 2)
  have Q0 : 0 < Q := mul_pos D0 (Real.sqrt_pos.mpr D0)
  have bd : ∀ c, |rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im| ≤ rim ρ₂ τ₂ c * (2 * ε * m / Q) := fun c => by
    rw [abs_mul, abs_of_nonneg (rim_nonneg _ _ _)]
    by_cases hc : c ∈ Ioo (τ₂ - ρ₂) (τ₂ + ρ₂)
    · refine mul_le_mul_of_nonneg_left ?_ (rim_nonneg _ _ _)
      have u : |c - τ₁| ≤ m := by
        have h1 : |c - τ₂| < ρ₂ := abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
        have h2 := abs_sub_le c τ₂ τ₁
        rw [abs_sub_comm τ₂ τ₁] at h2
        simp only [m]
        linarith
      have s1 := arc_small (η := 2 * ε - 1) (by linarith) r1 mr u
      have s2 := arc_small (η := 2 * ε + 1) (by linarith) r1 mr u
      have p : 0 < m / Q := div_pos m0 Q0
      have t1 : (2 * ε - 1) * m / Q = 2 * ε * (m / Q) - m / Q := by ring
      have t2 : (2 * ε + 1) * m / Q = 2 * ε * (m / Q) + m / Q := by ring
      have t3 : 2 * ε * m / Q = 2 * ε * (m / Q) := by ring
      rw [show (2 * ε - 1) * m / ((ρ₁ ^ 2 - m ^ 2) * √(ρ₁ ^ 2 - m ^ 2)) = _ from t1] at s1
      rw [show (2 * ε + 1) * m / ((ρ₁ ^ 2 - m ^ 2) * √(ρ₁ ^ 2 - m ^ 2)) = _ from t2] at s2
      rw [scene_im, t3]
      split_ifs
      · linarith
      · rw [abs_div, abs_two]
        refine (div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two).trans ?_
        linarith
    · rw [show rim ρ₂ τ₂ c = 0 from if_neg hc, zero_mul, zero_mul]
  have int : |∫ c, rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im| ≤ 2 * ε * m / Q := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((rim_integrable r2 τ₂).mul_const (2 * ε * m / Q)) (Eventually.of_forall bd)).trans (le_of_eq ?_)
    rw [integral_mul_const, rim_total r2, one_mul]
  rw [split_eq]
  calc _ ≤ 2 * (2 * ε * m / Q) := mul_le_mul_of_nonneg_left int zero_le_two
    _ = 4 * ε * m / Q := by ring

/-- **Inside of the cone of light something is left**, however large the distances are compared with the haze: at least one divided by the time that separates the events and `ρ₂`. -/
theorem bright (e : 1 / 2 < ε) (r1 : 0 < ρ₁) (r2 : 0 < ρ₂) {τ₁ τ₂ : ℝ} (late : √(ρ₁ ^ 2 + (2 * ε + 1) ^ 2) + ρ₂ ≤ τ₂ - τ₁) (a b : Bool) : 1 / (τ₂ - τ₁ + ρ₂) ≤ ‖split e r1 r2 τ₁ τ₂ a b‖ := by
  let u₁ := τ₂ - τ₁ + ρ₂
  have q0 : 0 < ρ₁ ^ 2 + (2 * ε + 1) ^ 2 := by positivity
  have s0 := Real.sqrt_pos.mpr q0
  have u0 : 0 < u₁ := by simp only [u₁]; linarith
  have bd : ∀ c, rim ρ₂ τ₂ c * (1 / (2 * u₁)) ≤ -(rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im) := fun c => by
    by_cases hc : c ∈ Ioo (τ₂ - ρ₂) (τ₂ + ρ₂)
    · rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (rim_nonneg _ _ _)
      have low : √(ρ₁ ^ 2 + (2 * ε + 1) ^ 2) ≤ c - τ₁ := by linarith [hc.1]
      have c0 : 0 < c - τ₁ := s0.trans_le low
      have sq : ρ₁ ^ 2 + (2 * ε + 1) ^ 2 ≤ (c - τ₁) ^ 2 := by
        rw [← Real.sq_sqrt q0.le]
        exact pow_le_pow_left₀ s0.le low 2
      have up : 1 / (2 * u₁) ≤ 1 / (2 * (c - τ₁)) := one_div_le_one_div_of_le (by linarith) (by simp only [u₁]; linarith [hc.2])
      have l1 := arc_large (ρ := ρ₁) (η := 2 * ε - 1) (by linarith) c0 (by nlinarith)
      have l2 := arc_large (ρ := ρ₁) (η := 2 * ε + 1) (by linarith) c0 sq
      rw [scene_im]
      split_ifs
      · linarith
      · linarith
    · rw [show rim ρ₂ τ₂ c = 0 from if_neg hc, zero_mul, zero_mul, neg_zero]
  have i : Integrable fun c => rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im := by
    have := (ripple_integrable e r2 τ₂ a b (scene e r1 τ₁ a b)).im.neg
    refine this.congr (Eventually.of_forall fun c => ?_)
    show -((rim ρ₂ τ₂ c : ℂ) * ⟪scene e r1 τ₁ a b, lone a b (ε - c * Complex.I)⟫_ℂ).im = _
    rw [Complex.im_ofReal_mul, ← inner_conj_symm, Complex.conj_im, mul_neg, neg_neg]
  have int : 1 / (2 * u₁) ≤ -∫ c, rim ρ₂ τ₂ c * (⟪lone a b (ε - c * Complex.I), scene e r1 τ₁ a b⟫_ℂ).im := by
    rw [← integral_neg]
    refine le_trans (le_of_eq ?_) (integral_mono ((rim_integrable r2 τ₂).mul_const _) i.neg bd)
    rw [integral_mul_const, rim_total r2, one_mul]
  rw [split_eq]
  have := (int.trans (neg_le_abs _))
  calc 1 / (τ₂ - τ₁ + ρ₂) = 2 * (1 / (2 * u₁)) := by simp only [u₁]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this zero_le_two

#print axioms root
#print axioms arc_small
#print axioms arc_large
#print axioms rim_averageC
#print axioms rim_pole
#print axioms ripple_right
#print axioms ripple_continuous
#print axioms ripple_bounded
#print axioms ripple_integrable
#print axioms scene_ring
#print axioms scene_wave
#print axioms split_eq
#print axioms scene_im
#print axioms dark
#print axioms bright
end Glow
