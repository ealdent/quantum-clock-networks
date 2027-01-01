import Window
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/- **A haze in time.** The weight `ε / (π ((t - c)² + ε²))` spreads an instant over the time `ε`, with wide wings. For a function that is smooth and bounded above the line of real times, the average with this weight is the value at the height `ε` (Poisson). -/
namespace Haze
open MeasureTheory Filter Topology Set Window
open scoped Real ComplexConjugate

/-- A positive function whose integrals over windows stay below a bound can be integrated. -/
theorem windows {f : ℝ → ℝ} (hc : Continuous f) (f0 : ∀ x, 0 ≤ f x) {C : ℝ} (h : ∀ n : ℕ, ∫ x in (-(n : ℝ))..n, f x ≤ C) : Integrable f := by
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall f0)]
  let g : ℕ → ℝ → ENNReal := fun n => (Ioc (-(n : ℝ)) n).indicator fun x => ENNReal.ofReal (f x)
  have mono : Monotone g := fun m n mn x => by
    have c : (m : ℝ) ≤ n := Nat.cast_le.mpr mn
    show (Ioc (-(m : ℝ)) m).indicator _ x ≤ (Ioc (-(n : ℝ)) n).indicator _ x
    by_cases h : x ∈ Ioc (-(m : ℝ)) m
    · rw [indicator_of_mem h, indicator_of_mem (Ioc_subset_Ioc (neg_le_neg c) c h)]
    · rw [indicator_of_notMem h]
      exact bot_le
  have sup : ∀ x, ⨆ n, g n x = ENNReal.ofReal (f x) := fun x => by
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · show (Ioc (-(n : ℝ)) n).indicator _ x ≤ _
      by_cases h : x ∈ Ioc (-(n : ℝ)) n
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact bot_le
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    rw [abs_lt] at hn
    refine le_trans (le_of_eq ?_) (le_iSup (fun n => g n x) n)
    show ENNReal.ofReal (f x) = (Ioc (-(n : ℝ)) n).indicator (fun x => ENNReal.ofReal (f x)) x
    rw [indicator_of_mem (show x ∈ Ioc (-(n : ℝ)) n from ⟨hn.1, hn.2.le⟩)]
  have m : ∀ n, Measurable (g n) := fun n => (ENNReal.measurable_ofReal.comp hc.measurable).indicator measurableSet_Ioc
  calc ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ x, ⨆ n, g n x := lintegral_congr fun x => (sup x).symm
    _ = ⨆ n, ∫⁻ x, g n x := lintegral_iSup m mono
    _ ≤ ENNReal.ofReal C := iSup_le fun n => by
      rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Eventually.of_forall f0), ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact ENNReal.ofReal_le_ofReal (h n)
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem bump_continuous {a : ℝ} (a0 : 0 < a) (c : ℝ) : Continuous fun t : ℝ => ((t - c) ^ 2 + a ^ 2)⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun t => by positivity

theorem bump_window {a : ℝ} (a0 : 0 < a) (n : ℕ) : ∫ t in (-(n : ℝ))..n, (t ^ 2 + a ^ 2)⁻¹ = 2 * a⁻¹ * Real.arctan (n / a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => a⁻¹ * Real.arctan (t / a)) (fun t _ => ?_) ((by simpa using bump_continuous a0 0 : Continuous fun t : ℝ => (t ^ 2 + a ^ 2)⁻¹).intervalIntegrable _ _)]
  · rw [neg_div, Real.arctan_neg]
    ring
  · refine (((Real.hasDerivAt_arctan (t / a)).comp t ((hasDerivAt_id t).div_const a)).const_mul a⁻¹).congr_deriv ?_
    field_simp
    ring

theorem bump_integrable {a : ℝ} (a0 : 0 < a) (c : ℝ) : Integrable fun t : ℝ => ((t - c) ^ 2 + a ^ 2)⁻¹ := by
  have z : Integrable fun t : ℝ => (t ^ 2 + a ^ 2)⁻¹ := windows (C := 2 * a⁻¹ * (π / 2)) (by simpa using bump_continuous a0 0) (fun t => by positivity) fun n => by
    rw [bump_window a0]
    exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)
  exact z.comp_sub_right c

theorem bump_total {a : ℝ} (a0 : 0 < a) (c : ℝ) : ∫ t : ℝ, ((t - c) ^ 2 + a ^ 2)⁻¹ = π / a := by
  rw [integral_sub_right_eq_self (fun t : ℝ => (t ^ 2 + a ^ 2)⁻¹) c]
  have i : Integrable fun t : ℝ => (t ^ 2 + a ^ 2)⁻¹ := by simpa using bump_integrable a0 0
  have w := whole (f := fun t => (((t ^ 2 + a ^ 2)⁻¹ : ℝ) : ℂ)) i.ofReal
  have e : ∀ n : ℕ, ∫ t in (-(n : ℝ))..n, (((t ^ 2 + a ^ 2)⁻¹ : ℝ) : ℂ) = ((2 * a⁻¹ * Real.arctan (n / a) : ℝ) : ℂ) := fun n => by
    rw [intervalIntegral.integral_ofReal, bump_window a0]
  simp only [e] at w
  rw [show ∫ t : ℝ, (((t ^ 2 + a ^ 2)⁻¹ : ℝ) : ℂ) = ((∫ t : ℝ, (t ^ 2 + a ^ 2)⁻¹ : ℝ) : ℂ) from integral_ofReal] at w
  have l : Tendsto (fun n : ℕ => ((2 * a⁻¹ * Real.arctan (n / a) : ℝ) : ℂ)) atTop (𝓝 ((2 * a⁻¹ * (π / 2) : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_)
    exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp (tendsto_natCast_atTop_atTop.atTop_div_const a0)
  rw [Complex.ofReal_injective (tendsto_nhds_unique w l)]
  field_simp

/-- The haze around the instant `c`. -/
noncomputable def haze (ε c t : ℝ) : ℝ := ε / π * ((t - c) ^ 2 + ε ^ 2)⁻¹

theorem haze_pos {ε : ℝ} (e0 : 0 < ε) (c t : ℝ) : 0 < haze ε c t := by unfold haze; positivity

theorem haze_continuous {ε : ℝ} (e0 : 0 < ε) (c : ℝ) : Continuous (haze ε c) := continuous_const.mul (bump_continuous e0 c)

theorem haze_integrable {ε : ℝ} (e0 : 0 < ε) (c : ℝ) : Integrable (haze ε c) := (bump_integrable e0 c).const_mul _

theorem haze_total {ε : ℝ} (e0 : 0 < ε) (c : ℝ) : ∫ t, haze ε c t = 1 := by
  simp only [haze]
  rw [integral_const_mul, bump_total e0]
  field_simp

/-- **The line of integration can be moved up**, for every function that stays below one that can be integrated and dies out. -/
theorem lift {H : ℂ → ℂ} {D : ℝ → ℝ} (Di : Integrable D) (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0)) {σ : ℝ} (s0 : 0 ≤ σ) (smooth : DifferentiableOn ℂ H {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ σ})
    (low : ∀ x y : ℝ, 0 ≤ y → y ≤ σ → ‖H (x + y * Complex.I)‖ ≤ D x) :
    Integrable (fun x : ℝ => H x) ∧ Integrable (fun x : ℝ => H (x + σ * Complex.I)) ∧ ∫ x : ℝ, H x = ∫ x : ℝ, H (x + σ * Complex.I) := by
  have cont : ∀ y : ℝ, 0 ≤ y → y ≤ σ → Continuous fun x : ℝ => H (x + y * Complex.I) := fun y h0 h1 =>
    smooth.continuousOn.comp_continuous (by fun_prop) fun x => by simp [h0, h1]
  have int : ∀ y : ℝ, 0 ≤ y → y ≤ σ → Integrable fun x : ℝ => H (x + y * Complex.I) := fun y h0 h1 =>
    Di.mono' (cont y h0 h1).aestronglyMeasurable (Eventually.of_forall fun x => low x y h0 h1)
  have i0 := int 0 le_rfl s0
  have i1 := int σ s0 le_rfl
  have side : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => ∫ y : ℝ in (0 : ℝ)..σ, H (s n + y * Complex.I)) atTop (𝓝 0) := fun s hs => by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using (Dz s hs).mul_const σ)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ) (f := fun y : ℝ => H (s n + y * Complex.I)) (C := D (s n)) fun y hy => by
      rw [uIoc_of_le s0] at hy
      exact low (s n) y hy.1.le hy.2
    rwa [sub_zero, abs_of_nonneg s0] at this
  have rect : ∀ n : ℕ, (∫ x : ℝ in (-(n : ℝ))..n, H (x + (0 : ℝ) * Complex.I)) - (∫ x : ℝ in (-(n : ℝ))..n, H (x + (σ : ℝ) * Complex.I)) + Complex.I • (∫ y : ℝ in (0 : ℝ)..σ, H ((n : ℝ) + y * Complex.I)) - Complex.I • (∫ y : ℝ in (0 : ℝ)..σ, H ((-(n : ℝ) : ℝ) + y * Complex.I)) = 0 := fun n => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ⟨-(n : ℝ), 0⟩ ⟨n, σ⟩ (smooth.mono fun ζ hζ => by
      have := (Complex.mem_reProdIm.mp hζ).2
      simp only [uIcc_of_le s0] at this
      exact this)
    exact this
  have l := (((whole i0).sub (whole i1)).add ((side (fun n => (n : ℝ)) fun n => abs_of_nonneg (Nat.cast_nonneg n)).const_smul Complex.I)).sub ((side (fun n => -(n : ℝ)) fun n => by rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg n)).const_smul Complex.I)
  have z := tendsto_nhds_unique (l.congr rect) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero, Complex.ofReal_zero, zero_mul] at z i0 i1
  exact ⟨i0, i1, sub_eq_zero.mp z⟩

/-- The wings of the bump die out. -/
theorem bump_far (a c B : ℝ) (s : ℕ → ℝ) (hs : ∀ n, |s n| = n) : Tendsto (fun n => B * ((s n - c) ^ 2 + a ^ 2)⁻¹) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n : ℝ) - |c|) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n => (s n - c) ^ 2 + a ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ t
    filter_upwards [t.eventually_ge_atTop 1] with n hn
    have h1 : (n : ℝ) - |c| ≤ |s n - c| := by
      have := abs_sub_abs_le_abs_sub (s n) c
      rwa [hs] at this
    have h2 : |s n - c| ^ 2 = (s n - c) ^ 2 := sq_abs _
    nlinarith [sq_nonneg a]
  simpa using g.inv_tendsto_atTop.const_mul B

theorem square_sum (w : ℂ) (c e : ℝ) : ‖w - (c + e * Complex.I)‖ ^ 2 = (w.re - c) ^ 2 + (w.im - e) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem slope_smooth {F : ℂ → ℂ} {U : Set ℂ} (o : IsOpen U) {p : ℂ} (hp : p ∈ U) (h : DifferentiableOn ℂ F U) : DifferentiableOn ℂ (dslope F p) U := fun z hz => by
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases e : z = p
  · obtain ⟨s, hs⟩ := h.analyticAt (o.mem_nhds hp)
    rw [e]
    exact hs.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  · exact (differentiableAt_dslope_of_ne e).mpr ((h z hz).differentiableAt (o.mem_nhds hz))

/-- **Poisson's formula.** Let `F` be smooth above the line of real times and a little below, and bounded above it. Seen through the haze around `c` it has the value at the height `ε` above `c`. -/
theorem poisson {F : ℂ → ℂ} {δ C : ℝ} (d0 : 0 < δ) (smooth : DifferentiableOn ℂ F {ζ | -δ < ζ.im}) (bound : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ C) {ε : ℝ} (e0 : 0 < ε) (c : ℝ) : ∫ t : ℝ, (haze ε c t : ℂ) * F t = F (c + ε * Complex.I) := by
  let p : ℂ := c + ε * Complex.I
  have pim : p.im = ε := by simp [p]
  have U : IsOpen {ζ : ℂ | -δ < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have pU : p ∈ {ζ : ℂ | -δ < ζ.im} := by show -δ < p.im; rw [pim]; linarith
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0 le_rfl)
  let h : ℂ → ℂ := dslope F p
  have hh : DifferentiableOn ℂ h {ζ | -δ < ζ.im} := slope_smooth U pU smooth
  let H : ℂ → ℂ := fun w => h w * (w - (c + (-ε : ℝ) * Complex.I))⁻¹
  have ne : ∀ w : ℂ, 0 ≤ w.im → w - (c + (-ε : ℝ) * Complex.I) ≠ 0 := fun w hw e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  have Hd : DifferentiableOn ℂ H {ζ | 0 ≤ ζ.im} := fun w hw => by
    have hw' : 0 ≤ w.im := hw
    refine ((hh.mono fun z hz => ?_) w hw).mul (((differentiableAt_id.sub_const _).inv (ne w hw')).differentiableWithinAt)
    have : 0 ≤ z.im := hz
    show -δ < z.im
    linarith
  -- near the point
  obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ Metric.closedBall p (ε / 2), ‖h w‖ ≤ B := (isCompact_closedBall p (ε / 2)).exists_bound_of_continuousOn (hh.continuousOn.mono fun w hw => by
    have h1 : ‖w - p‖ ≤ ε / 2 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    have h2 := (Complex.abs_im_le_norm (w - p)).trans h1
    rw [Complex.sub_im, pim, abs_le] at h2
    show -δ < w.im
    linarith)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB p (Metric.mem_closedBall_self (by linarith)))
  -- away from the point
  have away : ∀ w : ℂ, 0 ≤ w.im → w ≠ p → ‖h w‖ ≤ 2 * C / ‖w - p‖ := fun w hw wp => by
    show ‖dslope F p w‖ ≤ _
    rw [dslope_of_ne _ wp, slope_def_module, smul_eq_mul, norm_mul, norm_inv, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    have := bound w hw
    have := bound p (by rw [pim]; exact e0.le)
    linarith
  let D : ℝ → ℝ := fun x => (4 * C + B * ε) * ((x - c) ^ 2 + (ε / 2) ^ 2)⁻¹
  have low : ∀ w : ℂ, 0 ≤ w.im → ‖H w‖ ≤ D w.re := fun w hw => by
    have q0 : 0 < (w.re - c) ^ 2 + (ε / 2) ^ 2 := by positivity
    have n1 : ε ≤ ‖w - (c + (-ε : ℝ) * Complex.I)‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      have : (w - (c + (-ε : ℝ) * Complex.I)).im = w.im + ε := by simp
      rw [this]
      exact le_trans (by linarith) (le_abs_self _)
    have n2 : (w.re - c) ^ 2 + (ε / 2) ^ 2 ≤ ‖w - (c + (-ε : ℝ) * Complex.I)‖ ^ 2 := by
      rw [square_sum]
      nlinarith
    have m0 : 0 < ‖w - (c + (-ε : ℝ) * Complex.I)‖ := by linarith
    rw [show ‖H w‖ = ‖h w‖ * ‖w - (c + (-ε : ℝ) * Complex.I)‖⁻¹ by rw [norm_mul, norm_inv]]
    by_cases near : ‖w - p‖ ≤ ε / 2
    · have b := hB w (by rwa [Metric.mem_closedBall, dist_eq_norm])
      have re : (w.re - c) ^ 2 ≤ (ε / 2) ^ 2 := by
        have := square_sum w c ε
        have := pow_le_pow_left₀ (norm_nonneg _) near 2
        nlinarith [sq_nonneg (w.im - ε)]
      calc _ ≤ B * ε⁻¹ := mul_le_mul b (inv_anti₀ e0 n1) (by positivity) B0
        _ ≤ (4 * C + B * ε) * ((w.re - c) ^ 2 + (ε / 2) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ e0 q0]
          nlinarith [mul_nonneg C0 e0.le, mul_nonneg B0 (sub_nonneg.mpr re), sq_nonneg ε, mul_nonneg B0 (sq_nonneg ε)]
    · have far : ε / 2 < ‖w - p‖ := not_le.mp near
      have wp : w ≠ p := fun e => by rw [e, sub_self, norm_zero] at far; linarith
      have a := away w hw wp
      have s1 := square_sum w c ε
      have k0 : 0 < ‖w - p‖ := by linarith
      have prod : ((w.re - c) ^ 2 + (ε / 2) ^ 2) ≤ 2 * (‖w - p‖ * ‖w - (c + (-ε : ℝ) * Complex.I)‖) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        have h1 : ((w.re - c) ^ 2 + (ε / 2) ^ 2) ≤ 2 * ‖w - p‖ ^ 2 := by
          have := pow_lt_pow_left₀ far (by positivity) two_ne_zero
          nlinarith [sq_nonneg (w.im - ε)]
        calc ((w.re - c) ^ 2 + (ε / 2) ^ 2) ^ 2 = ((w.re - c) ^ 2 + (ε / 2) ^ 2) * ((w.re - c) ^ 2 + (ε / 2) ^ 2) := sq _
          _ ≤ (2 * ‖w - p‖ ^ 2) * ‖w - (c + (-ε : ℝ) * Complex.I)‖ ^ 2 := mul_le_mul h1 n2 q0.le (by positivity)
          _ ≤ _ := by nlinarith [mul_pos (pow_pos k0 2) (pow_pos m0 2)]
      calc _ ≤ 2 * C / ‖w - p‖ * ‖w - (c + (-ε : ℝ) * Complex.I)‖⁻¹ := mul_le_mul_of_nonneg_right a (by positivity)
        _ = 2 * C * (‖w - p‖ * ‖w - (c + (-ε : ℝ) * Complex.I)‖)⁻¹ := by field_simp
        _ ≤ 2 * C * (2 * ((w.re - c) ^ 2 + (ε / 2) ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) q0]
          linarith
        _ ≤ _ := by
          have : 0 ≤ B * ε * ((w.re - c) ^ 2 + (ε / 2) ^ 2)⁻¹ := by positivity
          show _ ≤ (4 * C + B * ε) * ((w.re - c) ^ 2 + (ε / 2) ^ 2)⁻¹
          linarith
  have Di : Integrable D := (bump_integrable (by linarith : 0 < ε / 2) c).const_mul _
  have up : ∀ Y : ℝ, 0 ≤ Y → Integrable (fun x : ℝ => H x) ∧ Integrable (fun x : ℝ => H (x + Y * Complex.I)) ∧ ∫ x : ℝ, H x = ∫ x : ℝ, H (x + Y * Complex.I) := fun Y Y0 =>
    lift Di (bump_far (ε / 2) c _) Y0 (Hd.mono fun w hw => hw.1) fun x y y0 _ => by simpa using low (x + y * Complex.I) (by simpa using y0)
  -- far above nothing is left
  have zero : ∫ x : ℝ, H x = 0 := by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun η h0 => ?_
    rw [zero_add]
    let Y : ℝ := ε + (2 * C * π / η + 1)
    have k0 : 0 < 2 * C * π / η + 1 := by positivity
    rw [(up Y (by positivity)).2.2]
    have est : ∀ x : ℝ, ‖H (x + Y * Complex.I)‖ ≤ 2 * C * ((x - c) ^ 2 + (2 * C * π / η + 1) ^ 2)⁻¹ := fun x => by
      have im : ((x : ℂ) + Y * Complex.I).im = Y := by simp
      have re : ((x : ℂ) + Y * Complex.I).re = x := by simp
      have w0 : 0 ≤ ((x : ℂ) + Y * Complex.I).im := by rw [im]; positivity
      have s1 := square_sum (x + Y * Complex.I) c ε
      have s2 := square_sum (x + Y * Complex.I) c (-ε)
      rw [im, re] at s1 s2
      have k1 : (2 * C * π / η + 1) ^ 2 ≤ (Y - ε) ^ 2 := by rw [show Y - ε = 2 * C * π / η + 1 by simp [Y]]
      have k2 : (Y - ε) ^ 2 ≤ (Y - -ε) ^ 2 := by
        have : 0 ≤ Y - ε := by simp only [Y]; linarith
        nlinarith
      have q0 : 0 < (x - c) ^ 2 + (2 * C * π / η + 1) ^ 2 := by positivity
      have a0 : 0 < ‖(x + Y * Complex.I : ℂ) - p‖ := norm_pos_iff.mpr fun e => by
        rw [show (x + Y * Complex.I : ℂ) - p = (x + Y * Complex.I : ℂ) - (c + ε * Complex.I) from rfl] at e
        rw [e, norm_zero] at s1
        nlinarith [sq_nonneg (x - c)]
      have a := away _ w0 fun e => by rw [e, sub_self, norm_zero] at a0; exact lt_irrefl _ a0
      have b0 : 0 < ‖(x + Y * Complex.I : ℂ) - (c + (-ε : ℝ) * Complex.I)‖ := norm_pos_iff.mpr (ne _ w0)
      have prod : (x - c) ^ 2 + (2 * C * π / η + 1) ^ 2 ≤ ‖(x + Y * Complex.I : ℂ) - p‖ * ‖(x + Y * Complex.I : ℂ) - (c + (-ε : ℝ) * Complex.I)‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, sq]
        refine mul_le_mul ?_ ?_ q0.le (by positivity)
        · refine le_of_le_of_eq ?_ s1.symm
          linarith
        · refine le_of_le_of_eq ?_ s2.symm
          linarith
      rw [show ‖H (x + Y * Complex.I)‖ = ‖h (x + Y * Complex.I)‖ * ‖(x + Y * Complex.I : ℂ) - (c + (-ε : ℝ) * Complex.I)‖⁻¹ by rw [norm_mul, norm_inv]]
      calc _ ≤ 2 * C / ‖(x + Y * Complex.I : ℂ) - p‖ * ‖(x + Y * Complex.I : ℂ) - (c + (-ε : ℝ) * Complex.I)‖⁻¹ := mul_le_mul_of_nonneg_right a (by positivity)
        _ = 2 * C * (‖(x + Y * Complex.I : ℂ) - p‖ * ‖(x + Y * Complex.I : ℂ) - (c + (-ε : ℝ) * Complex.I)‖)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ q0 prod) (by positivity)
    refine (norm_integral_le_of_norm_le ((bump_integrable k0 c).const_mul _) (Eventually.of_forall est)).trans ?_
    rw [integral_const_mul, bump_total k0, ← mul_div_assoc, div_le_iff₀ k0, mul_add, mul_div_cancel₀ _ h0.ne', mul_one]
    linarith
  have split : ∀ t : ℝ, (haze ε c t : ℂ) * F t = (haze ε c t : ℂ) * F p + (ε / π : ℂ) * H t := fun t => by
    have tp : (t : ℂ) - p ≠ 0 := fun e => by
      have := congrArg Complex.im e
      rw [Complex.sub_im, pim, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    have tq := ne t (by simp)
    have hF : F t = F p + (t - p) * h t := by
      have := sub_smul_dslope F p (t : ℂ)
      rw [smul_eq_mul] at this
      show F t = F p + (t - p) * dslope F p t
      rw [this]
      ring
    have hz : (haze ε c t : ℂ) = (ε / π : ℂ) * ((t - p) * (t - (c + (-ε : ℝ) * Complex.I)))⁻¹ := by
      rw [haze]
      push_cast
      congr 2
      simp only [p]
      ring_nf
      rw [Complex.I_sq]
      ring
    show _ = _ + (ε / π : ℂ) * (h t * ((t : ℂ) - (c + (-ε : ℝ) * Complex.I))⁻¹)
    rw [hF, mul_add, hz]
    field_simp
  simp only [split]
  refine (integral_add (f := fun t : ℝ => (haze ε c t : ℂ) * F p) (g := fun t : ℝ => (ε / π : ℂ) * H t) ((haze_integrable e0 c).ofReal.mul_const _) ((up 0 le_rfl).1.const_mul _)).trans ?_
  rw [integral_const_mul, zero, mul_zero, add_zero, integral_mul_const]
  rw [show ∫ t : ℝ, (haze ε c t : ℂ) = ((∫ t : ℝ, haze ε c t : ℝ) : ℂ) from integral_ofReal, haze_total e0, Complex.ofReal_one, one_mul]

#print axioms windows
#print axioms bump_continuous
#print axioms bump_window
#print axioms bump_integrable
#print axioms bump_total
#print axioms haze_pos
#print axioms haze_continuous
#print axioms haze_integrable
#print axioms haze_total
#print axioms lift
#print axioms bump_far
#print axioms square_sum
#print axioms slope_smooth
#print axioms poisson
end Haze
