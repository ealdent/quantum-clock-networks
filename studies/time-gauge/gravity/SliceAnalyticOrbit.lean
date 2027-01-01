import SliceAnalyticOrbitReal

/-! # Mean-energy lower bound for the real-axis return along any entire orbit -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {y : ℂ → E}

/-- Iterating the midpoint test controls every secant from below by its
tangent at the origin. A global convexity assumption is unnecessary. -/
private theorem dyadic_min {f : ℝ → ℝ} (h₀ : f 0 = 1) (hd : HasDerivAt f 0 0)
    (hm : ∀ t, 2*f t ≤ 1 + f (2*t)) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ f r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,h₀]
  let t (n : ℕ) := r * (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < t n := mul_pos h (pow_pos (by norm_num) _)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hp⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)<1/2).le (by norm_num : (1/2:ℝ)<1)).const_mul r
  have hs : Tendsto (fun n => (f (t n)-1)/t n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_add,h₀,smul_eq_mul,div_eq_inv_mul] using
      hd.tendsto_slope_zero_right.comp ht
  have he (n : ℕ) : (f (t n)-1)/t n ≤ (f r-1)/r := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      refine le_trans ?_ ih
      have hh : t n = 2*t (n+1) := by unfold t; rw [pow_succ]; ring
      have hk := hm (t (n+1))
      rw [← hh] at hk
      rw [div_le_div_iff₀ (hp _) (hp _)]
      conv_lhs => rw [hh]
      have hq := mul_le_mul_of_nonneg_right hk (hp (n+1)).le
      linarith only [hq]
  have hq := le_of_tendsto hs (Eventually.of_forall he)
  rw [le_div_iff₀ h,zero_mul] at hq
  exact sub_nonneg.mp hq

theorem response_lower_re (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (hn : ‖y 0‖ = 1) (x : ↥(domain U)) (hx : x.val = y 0) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * (⟪x.val,energy U x⟫_ℂ).re) ≤ (response y (r:ℂ)).re := by
  let e := (⟪x.val,energy U x⟫_ℂ).re
  let f (s : ℝ) := Real.exp (s*e) * (response y (s:ℂ)).re
  have h₀ : f 0 = 1 := by simp [f,response_zero hn]
  have hf : HasDerivAt f 0 0 := by
    have ha : HasDerivAt (fun t : ℝ => (response y (t:ℂ)).re) (-e) 0 := by
      have hc : HasDerivAt (fun t : ℝ => response y (t:ℂ)) (deriv (response y) 0) 0 := by
        simpa only [Complex.ofReal_zero] using
          ((response_differentiable hd) ((0:ℝ):ℂ)).hasDerivAt.comp_ofReal
      have hh : HasDerivAt (fun t : ℝ => (response y (t:ℂ)).re)
          (deriv (response y) 0).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
      rwa [response_deriv_re hd hshift x hx] at hh
    simpa only [f,Complex.ofReal_zero,response_zero hn,Complex.one_re,zero_mul,one_mul,
      Real.exp_zero,mul_one,add_neg_cancel] using (((hasDerivAt_id' (0:ℝ)).mul_const e).exp.mul ha)
  have hb : 1 ≤ f r := dyadic_min h₀ hf (hu.response_midpoint hd hshift hn e) hr
  have hp := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(r*e))).le
  simp only [f,mul_one,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hp
  rwa [neg_mul]

theorem response_lower (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (hn : ‖y 0‖ = 1) (x : ↥(domain U)) (hx : x.val = y 0) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * (⟪x.val,energy U x⟫_ℂ).re) ≤ ‖response y (r:ℂ)‖ :=
  (hu.response_lower_re hd hshift hn x hx hr).trans (Complex.re_le_norm _)

#print axioms response_lower_re
#print axioms response_lower
end ADM.Slice.GroupLaw
