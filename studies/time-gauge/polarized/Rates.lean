import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/- A state that moves evenly, so that the overlap of its values at two times depends on the difference of the times only. If this overlap can be differentiated twice, the state changes at a rate. -/
namespace Rates
open Filter Topology
open scoped InnerProductSpace

variable {K K' K'' : ℝ → ℂ}

/-- The mixed second difference of a function is close to its second derivative. -/
theorem mixed (d : ∀ t, HasDerivAt K (K' t) t) (d' : ∀ t, HasDerivAt K' (K'' t) t) (c : ContinuousAt K'' 0) {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ → ‖K (k - h) - K (-h) - K k + K 0 + h * k * K'' 0‖ ≤ ε * |h| * |k| := by
  obtain ⟨δ, dp, hd⟩ := Metric.continuousAt_iff.mp c ε e
  have dp2 : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, dp2, fun h k hh hk => ?_⟩
  have mem : ∀ x : ℝ, x ∈ Metric.ball (0 : ℝ) (δ / 2) ↔ |x| < δ / 2 := fun x => by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  -- the rate of the first difference
  have one : ∀ x : ℝ, |x| < δ / 2 → ‖K' (x - h) - K' x + h * K'' 0‖ ≤ ε * |h| := fun x hx => by
    have r : ∀ y ∈ Metric.ball (0 : ℝ) (δ / 2), HasDerivWithinAt (fun y : ℝ => K' (x - y) + y * K'' 0) (-K'' (x - y) + 1 * K'' 0) (Metric.ball 0 (δ / 2)) y := fun y _ => by
      have a : HasDerivAt (fun y : ℝ => K' (x - y)) (-K'' (x - y)) y := by simpa using (d' (x - y)).scomp y ((hasDerivAt_id y).const_sub x)
      exact (a.add ((hasDerivAt_id y).ofReal_comp.mul_const (K'' 0))).hasDerivWithinAt
    have b : ∀ y ∈ Metric.ball (0 : ℝ) (δ / 2), ‖-K'' (x - y) + 1 * K'' 0‖ ≤ ε := fun y hy => by
      have hy := (mem y).mp hy
      have : dist (x - y) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        have := abs_sub x y
        linarith
      have := hd this
      rw [dist_eq_norm] at this
      rw [one_mul, neg_add_eq_sub, norm_sub_rev]
      exact this.le
    have := (convex_ball (0 : ℝ) (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le r b ((mem 0).mpr (by simpa using dp2)) ((mem h).mpr hh)
    simp only [sub_zero, Complex.ofReal_zero, zero_mul, add_zero, Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring
  have r : ∀ x ∈ Metric.ball (0 : ℝ) (δ / 2), HasDerivWithinAt (fun x : ℝ => K (x - h) - K x + x * (h * K'' 0)) (K' (x - h) - K' x + 1 * (h * K'' 0)) (Metric.ball 0 (δ / 2)) x := fun x _ =>
    ((((d (x - h)).comp_sub_const x h).sub (d x)).add ((hasDerivAt_id x).ofReal_comp.mul_const (h * K'' 0))).hasDerivWithinAt
  have := (convex_ball (0 : ℝ) (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le r (fun x hx => by rw [one_mul]; exact one x ((mem x).mp hx)) ((mem 0).mpr (by simpa using dp2)) ((mem k).mpr hk)
  simp only [zero_sub, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- **A state that moves evenly changes at a rate**, if its overlaps can be differentiated twice. -/
theorem rate {f : ℝ → J} (even : ∀ s t, ⟪f s, f t⟫_ℂ = K (t - s)) (d : ∀ t, HasDerivAt K (K' t) t) (d' : ∀ t, HasDerivAt K' (K'' t) t) (c : ContinuousAt K'' 0) : ∃ v, HasDerivAt f v 0 := by
  let q : ℝ → J := fun h => h⁻¹ • (f h - f 0)
  have near : ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, h ≠ 0 → k ≠ 0 → |h| < δ → |k| < δ → ‖⟪q h, q k⟫_ℂ + K'' 0‖ ≤ ε := fun ε e => by
    obtain ⟨δ, dp, hd⟩ := mixed d d' c e
    refine ⟨δ, dp, fun h k h0 k0 hh hk => ?_⟩
    have h0' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have k0' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr k0
    have : ⟪q h, q k⟫_ℂ + K'' 0 = (h * k : ℂ)⁻¹ * (K (k - h) - K (-h) - K k + K 0 + h * k * K'' 0) := by
      have : ⟪q h, q k⟫_ℂ = (h : ℂ)⁻¹ * ((k : ℂ)⁻¹ * (K (k - h) - K (-h) - K k + K 0)) := by
        simp only [q, ← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, even, map_inv₀, Complex.conj_ofReal, sub_zero, zero_sub, sub_self, Complex.ofReal_inv]
        ring
      rw [this]
      field_simp
    rw [this, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ (mul_pos (abs_pos.mpr h0) (abs_pos.mpr k0))]
    refine (hd h k hh hk).trans (le_of_eq ?_)
    ring
  have cauchy : Cauchy (map q (𝓝[≠] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun η e => ?_⟩
    obtain ⟨δ, dp, hd⟩ := near (η ^ 2 / 8) (by positivity)
    refine ⟨q '' ({x | |x| < δ} ∩ {0}ᶜ), image_mem_map (inter_mem (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin), ?_⟩
    · have := Metric.ball_mem_nhds (0 : ℝ) dp
      refine mem_of_superset this fun x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact hx
    · rintro _ ⟨h, ⟨hh, h0⟩, rfl⟩ _ ⟨k, ⟨hk, k0⟩, rfl⟩
      have a := hd h h h0 h0 hh hh
      have b := hd h k h0 k0 hh hk
      have b' := hd k h k0 h0 hk hh
      have c := hd k k k0 k0 hk hk
      have e' : ((‖q h - q k‖ ^ 2 : ℝ) : ℂ) = (⟪q h, q h⟫_ℂ + K'' 0) - (⟪q h, q k⟫_ℂ + K'' 0) - (⟪q k, q h⟫_ℂ + K'' 0) + (⟪q k, q k⟫_ℂ + K'' 0) := by
        have : ((‖q h - q k‖ ^ 2 : ℝ) : ℂ) = ⟪q h - q k, q h - q k⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [this, inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      have n : ‖q h - q k‖ ^ 2 ≤ η ^ 2 / 2 := by
        have : ‖q h - q k‖ ^ 2 = ‖((‖q h - q k‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [this, e']
        refine (norm_add_le _ _).trans ?_
        have t := norm_sub_le ((⟪q h, q h⟫_ℂ + K'' 0) - (⟪q h, q k⟫_ℂ + K'' 0)) (⟪q k, q h⟫_ℂ + K'' 0)
        have t' := norm_sub_le (⟪q h, q h⟫_ℂ + K'' 0) (⟪q h, q k⟫_ℂ + K'' 0)
        linarith
      rw [dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 e.le (n.trans_lt ?_)
      linarith [pow_pos e 2]
  obtain ⟨v, hv⟩ := CompleteSpace.complete cauchy
  refine ⟨v, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  simp only [zero_add]
  exact hv

#print axioms mixed
#print axioms rate
end Rates
