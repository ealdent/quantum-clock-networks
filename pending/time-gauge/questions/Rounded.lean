import Weights
import Even
import Mathlib.Topology.ContinuousMap.Weierstrass

/- Smooth moments are enough. Let space be a line. A moment of the flat spacetime may have sharp bends. It is shown that close above and close below it there are smooth moments. -/
namespace Rounded
open Set Filter Topology MeasureTheory Weights
open scoped ContDiff

theorem poly_smooth (p : Polynomial ℝ) : ContDiff ℝ ∞ fun x => p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c => simpa only [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

/-- **A curve that is less steep than light has a smooth one near it, that is less steep than light too.** -/
theorem smoothen {C : ℝ → ℝ} {k L δ : ℝ} (k0 : 0 ≤ k) (k1 : k < 1) (lip : ∀ x y, |C x - C y| ≤ k * |x - y|) (L0 : 0 < L) (z : ∀ x, L ≤ |x| → C x = 0) (δ0 : 0 < δ) :
    ∃ G ∈ Weight, (∀ x, |G x - C x| ≤ δ) ∧ (∀ x, L + 2 ≤ |x| → G x = 0) ∧ ∀ x, |deriv G x| ≤ (1 + k) / 2 := by
  have cC : Continuous C := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at *
    exact lt_of_le_of_lt ((lip y x).trans (mul_le_of_le_one_left (abs_nonneg _) k1.le)) hy
  obtain ⟨h, h0, h1, hh⟩ : ∃ h, 0 < h ∧ h ≤ 1 ∧ h ≤ δ / 2 := ⟨min 1 (δ / 2), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  -- The mean over a short stretch has a slope that does not jump.
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, C t
  have dF : ∀ x, HasDerivAt F (C x) x := fun x => (cC.integral_hasStrictDerivAt 0 x).hasDerivAt
  let A : ℝ → ℝ := fun x => (F (x + h) - F x) / h
  let g : ℝ → ℝ := fun x => (C (x + h) - C x) / h
  have cg : Continuous g := ((cC.comp (continuous_id.add continuous_const)).sub cC).div_const _
  have dA : ∀ x, HasDerivAt A (g x) x := fun x => (((dF (x + h)).comp_add_const x h).sub (dF x)).div_const h
  have mean : ∀ x, ∃ y, x < y ∧ y < x + h ∧ A x = C y := fun x => by
    obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope F C (show x < x + h by linarith) (fun y _ => (dF y).continuousAt.continuousWithinAt) fun y _ => dF y
    refine ⟨y, hy.1, hy.2, ?_⟩
    rw [e, add_sub_cancel_left]
  have closeA : ∀ x, |A x - C x| ≤ δ / 2 := fun x => by
    obtain ⟨y, y₁, y₂, e⟩ := mean x
    rw [e]
    refine (lip y x).trans ((mul_le_of_le_one_left (abs_nonneg _) k1.le).trans ?_)
    rw [abs_of_pos (by linarith)]; linarith
  have zA : ∀ x, L + 1 ≤ |x| → A x = 0 := fun x hx => by
    obtain ⟨y, y₁, y₂, e⟩ := mean x
    rw [e]
    refine z y (le_abs'.mpr ?_)
    rcases le_abs'.mp hx with l | l
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have sg : ∀ x, |g x| ≤ k := fun x => by
    show |(C (x + h) - C x) / h| ≤ k
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have := lip (x + h) x
    rwa [add_sub_cancel_left, abs_of_pos h0] at this
  -- The edge, where the curve is brought down to zero.
  obtain ⟨D, D0, hD⟩ := bound (slope (plat_mem (a := -(L + 1)) (b := L + 1) one_pos))
  have M0 : 0 < 2 * (L + 2) := by linarith
  obtain ⟨ε, ε0, ε₁, ε₂⟩ : ∃ ε, 0 < ε ∧ ε * (2 * (L + 2)) ≤ δ / 2 ∧ ε * (1 + 2 * (L + 2) * D) ≤ (1 - k) / 2 := by
    refine ⟨min (δ / 2 / (2 * (L + 2))) ((1 - k) / 2 / (1 + 2 * (L + 2) * D)), lt_min (by positivity) (div_pos (by linarith) (by positivity)), ?_, ?_⟩
    · rw [← le_div_iff₀ M0]; exact min_le_left _ _
    · rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-(L + 2)) (L + 2) g cg.continuousOn ε ε0
  let Q : ℝ → ℝ := fun x => ∫ t in (-(L + 2))..x, P.eval t
  have dQ : ∀ x, HasDerivAt Q (P.eval x) x := fun x => ((poly_smooth P).continuous.integral_hasStrictDerivAt _ x).hasDerivAt
  have sQ : ContDiff ℝ ∞ Q := contDiff_infty_iff_deriv.mpr ⟨fun x => (dQ x).differentiableAt, by rw [funext fun x => (dQ x).deriv]; exact poly_smooth P⟩
  have Q0 : Q (-(L + 2)) = 0 := intervalIntegral.integral_same
  have near : ∀ x ∈ Icc (-(L + 2)) (L + 2), |Q x - A x| ≤ ε * (2 * (L + 2)) := fun x hx => by
    have := (convex_Icc (-(L + 2)) (L + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun x => Q x - A x) (C := ε) (x := -(L + 2)) (y := x) (fun y _ => ((dQ y).sub (dA y)).hasDerivWithinAt) (fun y hy => (hP y hy).le) (left_mem_Icc.mpr (by linarith)) hx
    have a0 : A (-(L + 2)) = 0 := zA _ (by rw [abs_neg]; exact le_abs.mpr (Or.inl (by linarith)))
    beta_reduce at this
    rw [Q0, a0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x - -(L + 2) by linarith [hx.1])] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) ε0.le)
  have mem : (fun x => Q x * plat (-(L + 1)) (L + 1) 1 x) ∈ Weight := mul sQ (plat_mem one_pos)
  have far : ∀ x, L + 2 ≤ |x| → plat (-(L + 1)) (L + 1) 1 x = 0 := fun x hx => by
    rcases le_abs'.mp hx with l | l
    · exact plat_left one_pos (by linarith)
    · exact plat_right one_pos (by linarith)
  refine ⟨_, mem, fun x => ?_, fun x hx => by show Q x * _ = 0; rw [far x hx, mul_zero], fun x => ?_⟩
  · have b := closeA x
    suffices |Q x * plat (-(L + 1)) (L + 1) 1 x - A x| ≤ δ / 2 by
      have := abs_add_le (Q x * plat (-(L + 1)) (L + 1) 1 x - A x) (A x - C x)
      rw [sub_add_sub_cancel] at this
      show |Q x * plat (-(L + 1)) (L + 1) 1 x - C x| ≤ δ
      linarith
    by_cases hx : L + 1 ≤ |x|
    · rw [zA x hx, sub_zero]
      by_cases hx' : L + 2 ≤ |x|
      · rw [far x hx', mul_zero, abs_zero]; linarith
      · have := near x ⟨(abs_lt.mp (not_le.mp hx')).1.le, (abs_lt.mp (not_le.mp hx')).2.le⟩
        rw [zA x hx, sub_zero] at this
        rw [abs_mul, abs_of_nonneg plat_nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg _) plat_le_one).trans (this.trans ε₁)
    · push_neg at hx
      rw [plat_one one_pos (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le, mul_one]
      exact (near x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩).trans ε₁
  · have dB : HasDerivAt (plat (-(L + 1)) (L + 1) 1) (deriv (plat (-(L + 1)) (L + 1) 1) x) x := ((plat_smooth.differentiable (by simp)) x).hasDerivAt
    have dG : deriv (fun x => Q x * plat (-(L + 1)) (L + 1) 1 x) x = P.eval x * plat (-(L + 1)) (L + 1) 1 x + Q x * deriv (plat (-(L + 1)) (L + 1) 1) x := ((dQ x).mul dB).deriv
    rw [dG]
    by_cases hx' : L + 2 < |x|
    · have flat : plat (-(L + 1)) (L + 1) 1 =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx')] with y hy
        exact far y hy.le
      rw [flat.deriv_eq, far x hx'.le, deriv_const, mul_zero, mul_zero, add_zero, abs_zero]; linarith
    · have inI : x ∈ Icc (-(L + 2)) (L + 2) := ⟨(abs_le.mp (not_lt.mp hx')).1, (abs_le.mp (not_lt.mp hx')).2⟩
      have p₁ : |P.eval x| ≤ k + ε := by
        have h₁ := (hP x inI).le
        have h₂ := abs_add_le (P.eval x - g x) (g x)
        rw [sub_add_cancel] at h₂
        linarith [sg x]
      have p₂ : |Q x * deriv (plat (-(L + 1)) (L + 1) 1) x| ≤ ε * (2 * (L + 2)) * D := by
        by_cases hx : L + 1 ≤ |x|
        · have := near x inI
          rw [zA x hx, sub_zero] at this
          rw [abs_mul]
          exact mul_le_mul this (hD x) (abs_nonneg _) (by positivity)
        · push_neg at hx
          have flat : plat (-(L + 1)) (L + 1) 1 =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
            exact plat_one one_pos (abs_lt.mp hy).1.le (abs_lt.mp hy).2.le
          rw [flat.deriv_eq, deriv_const, mul_zero, abs_zero]; positivity
      calc _ ≤ |P.eval x * plat (-(L + 1)) (L + 1) 1 x| + |Q x * deriv (plat (-(L + 1)) (L + 1) 1) x| := abs_add_le _ _
        _ ≤ (k + ε) + ε * (2 * (L + 2)) * D := by
          refine add_le_add ?_ p₂
          rw [abs_mul, abs_of_nonneg plat_nonneg]
          exact (mul_le_of_le_one_right (abs_nonneg _) plat_le_one).trans p₁
        _ ≤ (1 + k) / 2 := by nlinarith

/-- A smooth moment of the flat spacetime with one dimension of space. -/
def Moment := {T : Even.Cut univ 0 ℝ // ContDiff ℝ ∞ T.1}

/-- A curve with a small slope is less steep than light. -/
theorem less {T : ℝ → ℝ} {l : ℝ} (d : Differentiable ℝ T) (h : ∀ x, |deriv T x| ≤ l) : Even.Slope l T := fun x y => by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := T) (C := l) (x := y) (y := x) (fun x _ => d x) (fun x _ => h x) trivial trivial
  exact (le_abs_self _).trans this

/-- Beside every moment there is a smooth one, moved by a small amount to the later side (`e = 1`) or to the earlier side (`e = -1`). -/
theorem beside (U : Even.Cut univ 0 ℝ) {δ e : ℝ} (δ0 : 0 < δ) (he : |e| ≤ 1) : ∃ (T : Moment) (r : ℝ), 0 < r ∧ 2 * r ≤ δ ∧ ∀ x, ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ |T.1.1 x - U.1 x - e * r * b| ≤ r * b := by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, K, cK, hK⟩ := U.2
  have lip : ∀ x y, |U.1 x - U.1 y| ≤ k * |x - y| := fun x y => by
    have h₁ := sl x y
    have h₂ := sl y x
    rw [dist_comm] at h₂
    rw [Real.dist_eq] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  obtain ⟨ρ, hρ⟩ := cK.isBounded.subset_closedBall 0
  have z : ∀ x, |ρ| + 1 ≤ |x| → U.1 x = 0 := fun x hx => hK x fun h => by
    have := hρ h
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith [le_abs_self ρ]
  generalize hL : |ρ| + 1 = L at z
  have L0 : 0 < L := by rw [← hL]; positivity
  obtain ⟨D, D0, hD⟩ := bound (slope (plat_mem (a := -(L + 2)) (b := L + 2) one_pos))
  obtain ⟨r, r0, r₁, r₂⟩ : ∃ r, 0 < r ∧ 2 * r ≤ δ ∧ r * D ≤ (1 - k) / 4 := by
    refine ⟨min (δ / 2) ((1 - k) / 4 / (D + 1)), lt_min (by linarith) (div_pos (by linarith) (by linarith)), by linarith [min_le_left (δ / 2) ((1 - k) / 4 / (D + 1))], ?_⟩
    have p : 0 < min (δ / 2) ((1 - k) / 4 / (D + 1)) := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have := min_le_right (δ / 2) ((1 - k) / 4 / (D + 1))
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨G, mem, near, out, steep⟩ := smoothen k0 k1 lip L0 z r0
  have sB : ContDiff ℝ ∞ (plat (-(L + 2)) (L + 2) 1) := plat_smooth
  have sT : ContDiff ℝ ∞ fun x => G x + e * r * plat (-(L + 2)) (L + 2) 1 x := mem.1.add (contDiff_const.mul sB)
  have st : ∀ x, |deriv (fun x => G x + e * r * plat (-(L + 2)) (L + 2) 1 x) x| ≤ (1 + k) / 2 + (1 - k) / 4 := fun x => by
    have d : deriv (fun x => G x + e * r * plat (-(L + 2)) (L + 2) 1 x) x = deriv G x + e * r * deriv (plat (-(L + 2)) (L + 2) 1) x :=
      ((((mem.1.differentiable (by simp)) x).hasDerivAt).add ((((sB.differentiable (by simp)) x).hasDerivAt).const_mul (e * r))).deriv
    rw [d]
    refine (abs_add_le _ _).trans (add_le_add (steep x) ?_)
    rw [abs_mul, abs_mul, abs_of_pos r0]
    calc |e| * r * |deriv (plat (-(L + 2)) (L + 2) 1) x| ≤ 1 * r * D := mul_le_mul (mul_le_mul_of_nonneg_right he r0.le) (hD x) (abs_nonneg _) (by linarith)
      _ ≤ (1 - k) / 4 := by linarith
  refine ⟨⟨⟨fun x => G x + e * r * plat (-(L + 2)) (L + 2) 1 x, fun _ => trivial, ⟨(1 + k) / 2 + (1 - k) / 4, by linarith, by linarith, less (sT.differentiable (by simp)) st⟩, Icc (-(L + 3)) (L + 3), isCompact_Icc, fun x hx => ?_⟩, sT⟩, r, r0, r₁, fun x => ?_⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    show G x + e * r * plat (-(L + 2)) (L + 2) 1 x = 0
    rcases hx with h | h
    · rw [out x (le_abs'.mpr (Or.inl (by linarith))), plat_left one_pos (by linarith), mul_zero, add_zero]
    · rw [out x (le_abs'.mpr (Or.inr (by linarith))), plat_right one_pos (by linarith), mul_zero, add_zero]
  · refine ⟨plat (-(L + 2)) (L + 2) 1 x, plat_nonneg, plat_le_one, ?_⟩
    show |G x + e * r * plat (-(L + 2)) (L + 2) 1 x - U.1 x - e * r * plat (-(L + 2)) (L + 2) 1 x| ≤ _
    have same : G x + e * r * plat (-(L + 2)) (L + 2) 1 x - U.1 x - e * r * plat (-(L + 2)) (L + 2) 1 x = G x - U.1 x := by ring
    rw [same]
    by_cases hx : L + 2 ≤ |x|
    · rw [out x hx, z x (by linarith), sub_zero, abs_zero]
      exact mul_nonneg r0.le plat_nonneg
    · push_neg at hx
      rw [plat_one one_pos (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le, mul_one]
      exact near x

/-- **Smooth moments come close to all moments, from the later side and from the earlier side.** -/
theorem fine : Even.Fine fun T : Moment => T.1 where
  above := fun U δ δ0 => by
    obtain ⟨T, r, r0, r₁, h⟩ := beside U (e := 1) δ0 (by rw [abs_one])
    refine ⟨T, fun x => ?_⟩
    obtain ⟨b, b0, b1, hb⟩ := h x
    have := abs_le.mp hb
    have : r * b ≤ r := mul_le_of_le_one_right r0.le b1
    constructor <;> linarith
  below := fun U δ δ0 => by
    obtain ⟨T, r, r0, r₁, h⟩ := beside U (e := -1) δ0 (by rw [abs_neg, abs_one])
    refine ⟨T, fun x => ?_⟩
    obtain ⟨b, b0, b1, hb⟩ := h x
    have := abs_le.mp hb
    have : r * b ≤ r := mul_le_of_le_one_right r0.le b1
    constructor <;> linarith

#print axioms smoothen
#print axioms fine
end Rounded
