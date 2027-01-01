import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/- **A weight that has sharp ends leaves no trace that goes on smoothly.** Let a weight on the line vanish on a stretch, however short. Its trace is a smooth function on each side of the line. If the trace on the right side can be continued a little to the left, across the whole line, then it is zero everywhere, and so is the sum of the weight. -/
namespace Ends
open MeasureTheory Filter Topology Metric Set

/-- An integral depends smoothly on a complex number if the integrand does and has a common bound. -/
theorem holo {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℂ → α → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {bound : α → ℝ} (bi : Integrable bound μ)
    (m : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (F z) μ) (d : ∀ᵐ t ∂μ, DifferentiableOn ℂ (fun z => F z t) (ball z₀ r))
    (b : ∀ᵐ t ∂μ, ∀ z ∈ ball z₀ r, ‖F z t‖ ≤ bound t) : DifferentiableAt ℂ (fun z => ∫ t, F z t ∂μ) z₀ := by
  have int : ∀ z ∈ ball z₀ r, Integrable (F z) μ := fun z hz => bi.mono' (m z hz) (b.mono fun t h => h z hz)
  have near : ∀ᶠ h : ℂ in 𝓝[≠] 0, h ∈ ball (0 : ℂ) (r / 2) := nhdsWithin_le_nhds (ball_mem_nhds 0 (half_pos hr))
  have add : ∀ h : ℂ, h ∈ ball (0 : ℂ) (r / 2) → z₀ + h ∈ ball z₀ (r / 2) := fun h hh => by
    rw [mem_ball_zero_iff] at hh
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have sub : ball z₀ (r / 2) ⊆ ball z₀ r := ball_subset_ball (by linarith)
  have slope : ∀ᵐ t ∂μ, ∀ z ∈ ball z₀ (r / 2), ‖deriv (fun z => F z t) z‖ ≤ bound t / (r / 4) := (d.and b).mono fun t h z hz => by
    have s : closedBall z (r / 4) ⊆ ball z₀ r := fun w hw => by
      rw [mem_closedBall] at hw
      rw [mem_ball] at *
      linarith [dist_triangle w z z₀]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) (h.1.mono (closure_ball_subset_closedBall.trans s)).diffContOnCl fun w hw => h.2 w (s (sphere_subset_closedBall hw))
  have key : Tendsto (fun h : ℂ => ∫ t, h⁻¹ * (F (z₀ + h) t - F z₀ t) ∂μ) (𝓝[≠] 0) (𝓝 (∫ t, deriv (fun z => F z t) z₀ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => bound t / (r / 4)) ?_ ?_ (bi.div_const _) ?_
    · filter_upwards [near] with h hh
      exact ((m _ (sub (add h hh))).sub (m _ (mem_ball_self hr))).const_mul _
    · filter_upwards [near, self_mem_nhdsWithin] with h hh h0
      filter_upwards [slope, d] with t st dt
      have := (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le (f := fun z => F z t) (fun z hz => (dt z (sub hz)).differentiableAt (isOpen_ball.mem_nhds (sub hz))) st (mem_ball_self (half_pos hr)) (add h hh)
      rw [add_sub_cancel_left] at this
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr h0), mul_comm]
      exact this
    · filter_upwards [d] with t dt
      have := hasDerivAt_iff_tendsto_slope_zero.mp ((dt z₀ (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
      simpa [smul_eq_mul] using this
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr (key.congr' ?_)).differentiableAt
  filter_upwards [near] with h hh
  rw [integral_const_mul, integral_sub (int _ (sub (add h hh))) (int _ (mem_ball_self hr)), smul_eq_mul]

/-- **The trace** of a weight at a point `z` off the line. -/
noncomputable def trace (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, g t * (z + t * Complex.I)⁻¹

theorem far (z : ℂ) (t : ℝ) : |z.re| ≤ ‖z + t * Complex.I‖ := by
  have := Complex.abs_re_le_norm (z + t * Complex.I)
  simpa using this

/-- Off the line, and also on a stretch where the weight vanishes, the trace is smooth. -/
theorem trace_smooth {g : ℝ → ℂ} (gi : Integrable g) {a b : ℝ} (gz : ∀ t ∈ Ioo a b, g t = 0) {z : ℂ} (hz : z.re ≠ 0 ∨ -z.im ∈ Ioo a b) : DifferentiableAt ℂ (trace g) z := by
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ w ∈ ball z r, ∀ t, g t ≠ 0 → r ≤ ‖w + t * Complex.I‖ := by
    have key : ∀ r > 0, (∀ t, g t ≠ 0 → 2 * r ≤ ‖z + t * Complex.I‖) → ∃ r > 0, ∀ w ∈ ball z r, ∀ t, g t ≠ 0 → r ≤ ‖w + t * Complex.I‖ := fun r r0 h => ⟨r, r0, fun w hw t ht => by
      have h1 := h t ht
      rw [mem_ball, dist_eq_norm] at hw
      have : ‖z + t * Complex.I‖ ≤ ‖w + t * Complex.I‖ + ‖w - z‖ := by
        rw [show z + t * Complex.I = (w + t * Complex.I) - (w - z) by ring]
        exact norm_sub_le _ _
      linarith⟩
    rcases hz with h | h
    · exact key (|z.re| / 2) (by positivity) fun t _ => by linarith [far z t]
    · refine key (min (-z.im - a) (b + z.im) / 2) (half_pos (lt_min (by linarith [h.1]) (by linarith [h.2]))) fun t ht => ?_
      have im := Complex.abs_im_le_norm (z + t * Complex.I)
      have e : (z + t * Complex.I).im = z.im + t := by simp
      rw [e] at im
      refine le_trans ?_ im
      rw [mul_div_cancel₀ _ two_ne_zero]
      by_cases ta : t ≤ a
      · exact (min_le_left _ _).trans (by rw [abs_of_neg (by linarith [h.1])]; linarith)
      · have : b ≤ t := not_lt.mp fun tb => ht (gz t ⟨not_le.mp ta, tb⟩)
        exact (min_le_right _ _).trans (by linarith [le_abs_self (z.im + t)])
  have bd : ∀ w ∈ ball z r, ∀ t, ‖g t * (w + t * Complex.I)⁻¹‖ ≤ ‖g t‖ / r := fun w hw t => by
    by_cases g0 : g t = 0
    · simp [g0]
    · rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) r0 (hr w hw t g0)
  refine holo (F := fun w t => g t * (w + t * Complex.I)⁻¹) r0 (gi.norm.div_const r) (fun w _ => gi.aestronglyMeasurable.mul (by fun_prop : Measurable fun t : ℝ => (w + t * Complex.I)⁻¹).aestronglyMeasurable) (Eventually.of_forall fun t w hw => ?_) (Eventually.of_forall fun t w hw => bd w hw t)
  by_cases g0 : g t = 0
  · simp only [g0, zero_mul]
    exact differentiableWithinAt_const _
  · have : w + t * Complex.I ≠ 0 := norm_pos_iff.mp (r0.trans_le (hr w hw t g0))
    exact (((differentiableAt_id.add_const _).inv this).const_mul _).differentiableWithinAt

theorem trace_small (g : ℝ → ℂ) (gi : Integrable g) {z : ℂ} (hz : z.re ≠ 0) : ‖trace g z‖ ≤ (∫ t, ‖g t‖) / |z.re| := by
  rw [← integral_div]
  refine norm_integral_le_of_norm_le (gi.norm.div_const _) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (far z t)

/-- A smooth function on the whole plane that is at most `A / |x|` is zero. -/
theorem vanish {E : ℂ → ℂ} (h : Differentiable ℂ E) {A : ℝ} (A0 : 0 ≤ A) (b : ∀ z : ℂ, z.re ≠ 0 → ‖E z‖ ≤ A / |z.re|) (z : ℂ) : E z = 0 := by
  -- on the line
  have line : ∀ y : ℝ, E (y * Complex.I) = 0 := fun y => by
    have est : ∀ R : ℝ, 0 < R → ‖E (y * Complex.I)‖ ≤ 2 * A / R := fun R R0 => by
      let F : ℂ → ℂ := fun w => E (y * Complex.I + w) * (w ^ 2 + R ^ 2)
      have hF : Differentiable ℂ F := (h.comp (by fun_prop)).mul (by fun_prop)
      have c := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := 0) (w := 0) (R := R) countable_empty (mem_ball_self R0) hF.continuous.continuousOn fun w _ => hF w
      have bd : ∀ w ∈ sphere (0 : ℂ) R, ‖(w - 0)⁻¹ • F w‖ ≤ 2 * A := fun w hw => by
        rw [mem_sphere_zero_iff_norm] at hw
        have w0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact R0)
        have e : w ^ 2 + (R : ℂ) ^ 2 = w * (2 * w.re : ℝ) := by
          have : (R : ℂ) ^ 2 = w * starRingEnd ℂ w := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; rfl
          rw [this, ← Complex.add_conj]
          ring
        have e2 : (w - 0)⁻¹ • F w = E (y * Complex.I + w) * (2 * w.re : ℝ) := by
          simp only [F, e, sub_zero, smul_eq_mul]
          field_simp
        rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
        by_cases re : w.re = 0
        · rw [re]; simpa using A0
        · have := b (y * Complex.I + w) (by simpa using re)
          rw [show (y * Complex.I + w).re = w.re by simp] at this
          have p := abs_pos.mpr re
          calc _ ≤ A / |w.re| * (2 * |w.re|) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = 2 * A := by field_simp
      have n := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const R0.le bd
      rw [c] at n
      have v : F 0 = E (y * Complex.I) * (R : ℂ) ^ 2 := by simp [F]
      rw [v, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg R0.le] at n
      rw [le_div_iff₀ R0]
      nlinarith
    rw [← norm_le_zero_iff]
    have t : Tendsto (fun R : ℝ => 2 * A / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ge_of_tendsto t ((eventually_gt_atTop 0).mono est)
  have an : AnalyticOnNhd ℂ E univ := h.differentiableOn.analyticOnNhd isOpen_univ
  have fr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), E w = 0 := by
    have t : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero⟩
      have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
      simpa using this
    exact t.frequently (Frequently.of_forall fun n => line _)
  exact an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) fr (mem_univ z)

/-- **A weight that vanishes on a stretch has no trace that can be continued.** If the trace on the right goes on smoothly a little to the left, it is zero. -/
theorem across {g : ℝ → ℂ} (gi : Integrable g) {a b : ℝ} (ab : a < b) (gz : ∀ t ∈ Ioo a b, g t = 0) {δ : ℝ} (δ0 : 0 < δ) {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H {z | -δ < z.re})
    (e : ∀ z : ℂ, 0 < z.re → H z = trace g z) {z : ℂ} (hz : z.re ≠ 0) : trace g z = 0 := by
  have oH : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let p : ℂ := ((-((a + b) / 2) : ℝ) : ℂ) * Complex.I
  have pre : p.re = 0 := by simp [p]
  have pim : p.im = -((a + b) / 2) := by simp [p]
  let ρ := min δ ((b - a) / 2)
  have ρ0 : 0 < ρ := lt_min δ0 (by linarith)
  have inside : ∀ w ∈ ball p ρ, -δ < w.re ∧ -w.im ∈ Ioo a b := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have r := (Complex.abs_re_le_norm (w - p)).trans_lt (hw.trans_le (min_le_left _ _))
    have i := (Complex.abs_im_le_norm (w - p)).trans_lt (hw.trans_le (min_le_right _ _))
    rw [Complex.sub_re, pre, sub_zero, abs_lt] at r
    rw [Complex.sub_im, pim, abs_lt] at i
    exact ⟨r.1, by linarith [i.2], by linarith [i.1]⟩
  have one : EqOn H (trace g) (ball p ρ) := by
    refine ((hd.mono fun w hw => (inside w hw).1).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((show DifferentiableOn ℂ (trace g) (ball p ρ) from fun w hw => (trace_smooth gi gz (Or.inr (inside w hw).2)).differentiableWithinAt).analyticOnNhd isOpen_ball) (convex_ball p ρ).isPreconnected (z₀ := p + (ρ / 2 : ℝ)) ?_ ?_
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · have : (p + (ρ / 2 : ℝ)).re = ρ / 2 := by rw [Complex.add_re, pre, zero_add, Complex.ofReal_re]
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 0 < (p + (ρ / 2 : ℝ)).re by rw [this]; positivity)] with w hw
      exact e w hw
  have oS : IsOpen {w : ℂ | -δ < w.re ∧ w.re < 0} := oH.inter (isOpen_lt Complex.continuous_re continuous_const)
  have cS : IsPreconnected {w : ℂ | -δ < w.re ∧ w.re < 0} := ((convex_halfSpace_re_gt (-δ)).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have two : EqOn H (trace g) {w : ℂ | -δ < w.re ∧ w.re < 0} := by
    have q : p + (-(ρ / 2) : ℝ) ∈ ball p ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ((hd.mono fun w hw => hw.1).analyticOnNhd oS).eqOn_of_preconnected_of_eventuallyEq
      ((show DifferentiableOn ℂ (trace g) _ from fun w hw => (trace_smooth gi gz (Or.inl hw.2.ne)).differentiableWithinAt).analyticOnNhd oS) cS (z₀ := p + (-(ρ / 2) : ℝ)) ?_ ?_
    · refine ⟨(inside _ q).1, ?_⟩
      rw [Complex.add_re, pre, zero_add, Complex.ofReal_re]
      linarith
    · filter_upwards [isOpen_ball.mem_nhds q] with w hw
      exact one hw
  classical
  let E : ℂ → ℂ := fun w => if -δ < w.re then H w else trace g w
  have on : ∀ w : ℂ, w.re ≠ 0 → E w = trace g w := fun w hw => by
    show (if -δ < w.re then H w else trace g w) = trace g w
    split_ifs with h
    · rcases hw.lt_or_gt with l | l
      · exact two ⟨h, l⟩
      · exact e w l
    · rfl
  have hE : Differentiable ℂ E := fun w => by
    by_cases h : -δ < w.re
    · refine ((hd w h).differentiableAt (oH.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [oH.mem_nhds h] with v hv
      exact if_pos hv
    · have l : w.re < 0 := by linarith [not_lt.mp h]
      refine (trace_smooth gi gz (Or.inl l.ne)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds l] with v hv
      exact on v (ne_of_lt hv)
  rw [← on z hz]
  exact vanish hE (integral_nonneg fun t => norm_nonneg _) (fun w hw => by rw [on w hw]; exact trace_small g gi hw) z

/-- **The whole weight is zero** if its trace is. -/
theorem total {g : ℝ → ℂ} (gi : Integrable g) (h : ∀ x : ℝ, 0 < x → trace g x = 0) : ∫ t, g t = 0 := by
  have t : Tendsto (fun x : ℝ => ∫ t : ℝ, g t * (x * (x + t * Complex.I)⁻¹)) atTop (𝓝 (∫ t, g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) (Eventually.of_forall fun x => gi.aestronglyMeasurable.mul (by fun_prop : Measurable fun t : ℝ => (x : ℂ) * (x + t * Complex.I)⁻¹).aestronglyMeasurable) ?_ gi.norm (Eventually.of_forall fun t => ?_)
    · filter_upwards [eventually_gt_atTop 0] with x x0
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have := far (x : ℂ) t
      rw [Complex.ofReal_re, abs_of_pos x0] at this
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg x0.le, ← div_eq_mul_inv]
      exact (div_le_one (x0.trans_le this)).mpr this
    · have l : Tendsto (fun x : ℝ => (1 + ((x⁻¹ : ℝ) : ℂ) * (t * Complex.I))⁻¹) atTop (𝓝 1) := by
        have a := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul_const (t * Complex.I)
        have b := (a.const_add 1).inv₀ (by simp)
        simpa using b
      have l' : Tendsto (fun x : ℝ => (x : ℂ) * (x + t * Complex.I)⁻¹) atTop (𝓝 1) := by
        refine l.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x x0
        have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr x0.ne'
        rw [show (x : ℂ) + t * Complex.I = x * (1 + ((x⁻¹ : ℝ) : ℂ) * (t * Complex.I)) by push_cast; field_simp, mul_inv]
        field_simp
      simpa using l'.const_mul (g t)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with x x0
  have : ∫ t : ℝ, g t * (x * (x + t * Complex.I)⁻¹) = x * trace g x := by
    rw [trace, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [this, h x x0, mul_zero]

/-- Two mirror points tell the sum of the weight under a peak. -/
theorem peak {g : ℝ → ℂ} (gi : Integrable g) {x : ℝ} (x0 : 0 < x) (s : ℝ) : ∫ t : ℝ, g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) = (trace g (x - s * Complex.I) - trace g (-x - s * Complex.I)) / 2 := by
  have int : ∀ z : ℂ, z.re ≠ 0 → Integrable fun t : ℝ => g t * (z + t * Complex.I)⁻¹ := fun z hz => by
    refine (gi.norm.div_const |z.re|).mono' (gi.aestronglyMeasurable.mul (by fun_prop : Measurable fun t : ℝ => (z + t * Complex.I)⁻¹).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (far z t)
  have r1 : (x - s * Complex.I : ℂ).re ≠ 0 := by simpa using x0.ne'
  have r2 : (-x - s * Complex.I : ℂ).re ≠ 0 := by simpa using x0.ne'
  rw [trace, trace, ← integral_sub (int _ r1) (int _ r2), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) = (g t * (x - s * Complex.I + t * Complex.I)⁻¹ - g t * (-x - s * Complex.I + t * Complex.I)⁻¹) / 2
  have n1 : (x - s * Complex.I + t * Complex.I : ℂ) ≠ 0 := fun h => x0.ne' (by simpa using congrArg Complex.re h)
  have n2 : (-x - s * Complex.I + t * Complex.I : ℂ) ≠ 0 := fun h => x0.ne' (by simpa using congrArg Complex.re h)
  have q : (x ^ 2 + (t - s) ^ 2 : ℂ) = (x - s * Complex.I + t * Complex.I) * (x + s * Complex.I - t * Complex.I) := by
    linear_combination ((t - s) ^ 2 : ℂ) * Complex.I_sq
  have n4 : (x + s * Complex.I - t * Complex.I : ℂ) ≠ 0 := fun h => x0.ne' (by simpa using congrArg Complex.re h)
  have m : (-x - s * Complex.I + t * Complex.I : ℂ) = -(x + s * Complex.I - t * Complex.I) := by ring
  have pq : ∀ P Q : ℂ, P ≠ 0 → Q ≠ 0 → 2 * (x : ℂ) = P + Q → (x : ℂ) / (P * Q) = (P⁻¹ + Q⁻¹) / 2 := fun P Q hP hQ e => by
    field_simp
    linear_combination e
  push_cast
  rw [q, m, inv_neg, pq _ _ n1 n4 (by ring)]
  ring

/-- The sum over a stretch of the sums under the peaks. -/
theorem sweep {g : ℝ → ℂ} (gi : Integrable g) (h : ∀ z : ℂ, z.re ≠ 0 → trace g z = 0) (c d : ℝ) {x : ℝ} (x0 : 0 < x) : ∫ t, g t * ((Real.arctan ((d - t) / x) - Real.arctan ((c - t) / x) : ℝ) : ℂ) = 0 := by
  have inner : ∀ t : ℝ, ∫ s in c..d, ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) = ((Real.arctan ((d - t) / x) - Real.arctan ((c - t) / x) : ℝ) : ℂ) := fun t => by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.arctan ((s - t) / x)) (fun s _ => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · have := (Real.hasDerivAt_arctan ((s - t) / x)).comp s (((hasDerivAt_id s).sub_const t).div_const x)
      refine this.congr_deriv ?_
      have p : 0 < x ^ 2 + (t - s) ^ 2 := by positivity
      have p' : 0 < 1 + ((s - t) / x) ^ 2 := by positivity
      field_simp
      ring
    · exact continuous_const.div (by fun_prop) fun s => by positivity
  have pk : ∀ s, ∫ t : ℝ, g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) = 0 := fun s => by
    rw [peak gi x0, h _ (by simpa using x0.ne'), h _ (by simpa using x0.ne')]
    simp
  have meas : Integrable (Function.uncurry fun (t s : ℝ) => g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ)) (volume.prod (volume.restrict (uIoc c d))) := by
    have fin : IsFiniteMeasure (volume.restrict (uIoc c d)) := ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have b := (gi.norm.div_const x).mul_prod (integrable_const (1 : ℝ) (μ := volume.restrict (uIoc c d)))
    have c1 : Continuous fun p : ℝ × ℝ => ((x / (x ^ 2 + (p.1 - p.2) ^ 2) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun p => by positivity)
    refine b.mono' (gi.aestronglyMeasurable.comp_fst.mul c1.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    show ‖g p.1 * ((x / (x ^ 2 + (p.1 - p.2) ^ 2) : ℝ) : ℂ)‖ ≤ ‖g p.1‖ / x * 1
    rw [norm_mul, mul_one, div_eq_mul_inv ‖g p.1‖ x]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have q : 0 < x ^ 2 + (p.1 - p.2) ^ 2 := by positivity
    have : x⁻¹ * x ^ 2 = x := by field_simp
    rw [Complex.norm_real, Real.norm_of_nonneg (div_pos x0 q).le, div_le_iff₀ q]
    nlinarith [mul_nonneg (inv_pos.mpr x0).le (sq_nonneg (p.1 - p.2))]
  calc _ = ∫ t, ∫ s in c..d, g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) := integral_congr_ae (Eventually.of_forall fun t => by
          show _ = ∫ s in c..d, g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ)
          rw [intervalIntegral.integral_const_mul, inner])
    _ = ∫ s in c..d, ∫ t, g t * ((x / (x ^ 2 + (t - s) ^ 2) : ℝ) : ℂ) := by
          simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
          rw [integral_smul, integral_integral_swap meas]
    _ = 0 := by simp only [pk, intervalIntegral.integral_zero]

/-- The sum over any stretch is zero. -/
theorem stretch {g : ℝ → ℂ} (gi : Integrable g) (h : ∀ z : ℂ, z.re ≠ 0 → trace g z = 0) {c d : ℝ} (cd : c < d) : ∫ t in Ioc c d, g t = 0 := by
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have x0 : ∀ n, 0 < x n := fun n => by positivity
  have grow : ∀ v : ℝ, Tendsto (fun n => Real.arctan (v / x n)) atTop (𝓝 (if 0 < v then Real.pi / 2 else if v < 0 then -(Real.pi / 2) else 0)) := fun v => by
    have e : ∀ n, v / x n = v * ((n : ℝ) + 1) := fun n => by simp [x]
    have up : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simp only [e]
    split_ifs with p q
    · exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp (up.const_mul_atTop p)
    · exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp (up.const_mul_atTop_of_neg q)
    · have : v = 0 := le_antisymm (not_lt.mp p) (not_lt.mp q)
      simp [this]
  have bd : ∀ v, |Real.arctan v| ≤ Real.pi / 2 := fun v => abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan v).le, (Real.arctan_lt_pi_div_two v).le⟩
  have lim : Tendsto (fun n => ∫ t, g t * ((Real.arctan ((d - t) / x n) - Real.arctan ((c - t) / x n) : ℝ) : ℂ)) atTop (𝓝 (∫ t, (Ioc c d).indicator (fun t => g t * (Real.pi : ℂ)) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ * Real.pi) (Eventually.of_forall fun n => gi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)) (Eventually.of_forall fun n => Eventually.of_forall fun t => ?_) (gi.norm.mul_const _) ?_
    · exact Complex.continuous_ofReal.comp ((Real.continuous_arctan.comp (by fun_prop)).sub (Real.continuous_arctan.comp (by fun_prop)))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (norm_nonneg _)
      linarith [bd ((d - t) / x n), bd ((c - t) / x n)]
    · have ne : ∀ᵐ t : ℝ, t ≠ c ∧ t ≠ d := Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton c)) (compl_mem_ae_iff.mpr (measure_singleton d))
      filter_upwards [ne] with t ⟨tc, td⟩
      have l := ((Complex.continuous_ofReal.tendsto _).comp ((grow (d - t)).sub (grow (c - t)))).const_mul (g t)
      refine l.congr' (Eventually.of_forall fun n => rfl) |>.trans (le_of_eq ?_)
      congr 1
      by_cases i : t ∈ Ioc c d
      · rw [indicator_of_mem i, if_pos (by linarith [lt_of_le_of_ne i.2 td]), if_neg (by linarith [i.1]), if_pos (by linarith [i.1])]
        congr 2
        ring
      · rw [indicator_of_notMem i]
        rcases lt_or_gt_of_ne tc with l | l
        · rw [if_pos (by linarith), if_pos (by linarith)]
          simp
        · have : d < t := lt_of_le_of_ne (not_lt.mp fun q => i ⟨l, q.le⟩) (Ne.symm td)
          rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos (by linarith)]
          simp
  have z := tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => (sweep gi h c d (x0 n)).symm)
  rw [integral_indicator measurableSet_Ioc, integral_mul_const] at z
  exact (mul_eq_zero.mp z).resolve_right (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- **The weight is zero** if its trace is. -/
theorem nowhere {g : ℝ → ℂ} (gi : Integrable g) (h : ∀ z : ℂ, z.re ≠ 0 → trace g z = 0) : g =ᵐ[volume] 0 := by
  have all : ∀ s, MeasurableSet s → ∫ t in s, g t = 0 := fun s hs => by
    induction s, hs using MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Ioc ℝ ▸ (BorelSpace.measurable_eq (α := ℝ))) (isPiSystem_Ioc id id) with
    | empty => simp
    | basic u hu =>
      obtain ⟨c, d, cd, rfl⟩ := hu
      exact stretch gi h cd
    | compl u hu ih =>
      have := integral_add_compl hu gi
      rw [ih, total gi fun x x0 => h x (by simpa using x0.ne'), zero_add] at this
      exact this
    | iUnion f dj mf ih =>
      rw [integral_iUnion mf dj gi.integrableOn]
      simp [ih]
  exact gi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => all s hs

/-- Two smooth functions on a half-plane that agree far to the right agree everywhere. -/
theorem unique {c d : ℝ} {F K : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | c < z.re}) (hK : DifferentiableOn ℂ K {z | c < z.re}) (h : ∀ z : ℂ, d < z.re → F z = K z) {z : ℂ} (hz : c < z.re) : F z = K z := by
  have o : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hF.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hK.analyticOnNhd o) (convex_halfSpace_re_gt c).isPreconnected (z₀ := ((|c| + |d| + 1 : ℝ) : ℂ)) ?_ ?_ hz
  · show c < ((|c| + |d| + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [le_abs_self c, abs_nonneg d]
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show d < ((|c| + |d| + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith [le_abs_self d, abs_nonneg c])] with w hw
    exact h w hw

/-- What smooth functions come near to on a disc is smooth. -/
theorem limit {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (R0 : 0 < R) (h : ∀ ε > 0, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c R) ∧ ∀ z ∈ closedBall c R, ‖F z - f z‖ ≤ ε) : DifferentiableAt ℂ F c := by
  have cont : ContinuousOn F (closedBall c R) := by
    refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
    obtain ⟨ε, e0, he⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨f, hf, hd⟩ := h (ε / 2) (half_pos e0)
    exact ⟨f, hf.continuousOn, fun z hz => he (by rw [dist_eq_norm]; linarith [hd z hz])⟩
  have ci : CircleIntegrable F c R := (cont.mono sphere_subset_closedBall).circleIntegrable R0.le
  have form : ∀ w ∈ ball c R, F w = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • F z := fun w hw => by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have dw : 0 < R - dist w c := by rw [mem_ball] at hw; linarith
    refine le_of_forall_pos_le_add fun ε e0 => ?_
    rw [zero_add]
    let K := 1 + R * (R - dist w c)⁻¹
    have K0 : 0 < K := by positivity
    obtain ⟨f, hf, hd⟩ := h (ε / K) (by positivity)
    have a := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := c) (w := w) (R := R) (f := f) countable_empty hw hf.continuousOn fun v hv => (hf v (ball_subset_closedBall hv.1)).differentiableAt (closedBall_mem_nhds_of_mem hv.1)
    have away : ∀ z ∈ sphere c R, R - dist w c ≤ ‖z - w‖ := fun z hz => by
      rw [mem_sphere] at hz
      rw [← dist_eq_norm]
      linarith [dist_triangle_right z c w, dist_triangle z w c]
    have inv : ContinuousOn (fun z => (z - w)⁻¹) (sphere c R) := (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => norm_pos_iff.mp (dw.trans_le (away z hz))
    have i1 : CircleIntegrable (fun z => (z - w)⁻¹ • F z) c R := (inv.smul (cont.mono sphere_subset_closedBall)).circleIntegrable R0.le
    have i2 : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c R := (inv.smul (hf.continuousOn.mono sphere_subset_closedBall)).circleIntegrable R0.le
    have n := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := c) (R := R) (C := (R - dist w c)⁻¹ * (ε / K)) (f := fun z => (z - w)⁻¹ • F z - (z - w)⁻¹ • f z) R0.le fun z hz => by
      show ‖(z - w)⁻¹ • F z - (z - w)⁻¹ • f z‖ ≤ _
      rw [← smul_sub, norm_smul, norm_inv]
      exact mul_le_mul (inv_anti₀ dw (away z hz)) (hd z (sphere_subset_closedBall hz)) (norm_nonneg _) (by positivity)
    rw [circleIntegral.integral_sub i1 i2, smul_sub, a] at n
    have e : F w - (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • F z) = (F w - f w) - ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • F z) - f w) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (hd w (ball_subset_closedBall hw)) n).trans (le_of_eq ?_))
    simp only [K]
    field_simp
  let R' : NNReal := ⟨R, R0.le⟩
  have ps := hasFPowerSeriesOn_cauchy_integral (f := F) (c := c) (R := R') ci R0
  refine ps.differentiableOn.differentiableAt (EMetric.ball_mem_nhds c (ENNReal.coe_pos.mpr R0)) |>.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds c R0] with w hw
  exact form w hw

#print axioms holo
#print axioms far
#print axioms trace_smooth
#print axioms trace_small
#print axioms vanish
#print axioms across
#print axioms total
#print axioms peak
#print axioms sweep
#print axioms stretch
#print axioms nowhere
#print axioms unique
#print axioms limit
end Ends
