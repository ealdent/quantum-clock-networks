import ModularTime.AreaOrderIntegral

/-! The logarithmic slope is ordered at all positive scales.
The hypotheses are met by the modified Bessel function K₀ via its ODE
and its classical positive integral. No asymptotic expansion is used. -/
noncomputable section
namespace ModularTime.Gowdy.Nicholson
open Real Set MeasureTheory
set_option maxHeartbeats 900000

structure Kernel where
  K : ℝ → ℝ
  L : ℝ → ℝ
  positive : ∀ t : ℝ, 0 < t → 0 < K t
  dominates : ∀ t : ℝ, 0 < t → K t < L t
  dK : ∀ t : ℝ, 0 < t → HasDerivAt K (-L t) t
  dL : ∀ t : ℝ, 0 < t → HasDerivAt L (-K t - L t/t) t

namespace Kernel
variable (A : Kernel) {a b x : ℝ}

def quotient (t : ℝ) := t*A.L t/A.K t

theorem increasing {f : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 < t → ∃ u : ℝ, 0 < u ∧ HasDerivAt f u t) :
    StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
  · intro t ht
    obtain ⟨_,_,d⟩ := h t ht
    exact d.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,hu,d⟩ := h t (interior_subset ht)
    rwa [d.deriv]

theorem quotient_strict : StrictMonoOn A.quotient (Ioi 0) := by
  refine increasing fun t ht => ?_
  have hp := A.positive t ht
  have h := (((hasDerivAt_id' t).mul (A.dL t ht)).div (A.dK t ht) hp.ne')
  refine ⟨t*(A.L t ^ 2 - A.K t ^ 2)/A.K t ^ 2,?_,?_⟩
  · have hi := A.dominates t ht
    have : 0 < A.L t ^ 2 - A.K t ^ 2 := by nlinarith
    positivity
  · convert h using 1
    dsimp
    field_simp
    ring

theorem ratio_strict (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (fun y => A.K (a*y)/A.K (b*y)) (Ioi 0) := by
  have hb := ha.trans hab
  refine increasing fun t ht => ?_
  have ha' := mul_pos ha ht
  have hb' := mul_pos hb ht
  have hp := A.positive (a*t) ha'
  have hq := A.positive (b*t) hb'
  have he := A.quotient_strict ha' hb' (mul_lt_mul_of_pos_right hab ht)
  have h₁ : HasDerivAt (fun y => A.K (a*y)) (-A.L (a*t)*a) t := by
    simpa using (A.dK (a*t) ha').comp t ((hasDerivAt_id' t).const_mul a)
  have h₂ : HasDerivAt (fun y => A.K (b*y)) (-A.L (b*t)*b) t := by
    simpa using (A.dK (b*t) hb').comp t ((hasDerivAt_id' t).const_mul b)
  refine ⟨_,?_,h₁.div h₂ hq.ne'⟩
  apply div_pos _ (sq_pos_of_pos hq)
  unfold quotient at he
  rw [div_lt_div_iff₀ hp hq] at he
  apply pos_of_mul_pos_left _ ht.le
  linarith only [he]

def density (a y : ℝ) := A.K (a*y) / √(1+y^2)

theorem strict (ha : 0 < a) (hab : a < b)
    (hf : Integrable (A.density b) μ) (hg : Integrable (A.density a) μ)
    (hf' : Integrable (fun y => score y * A.density b y) μ)
    (hg' : Integrable (fun y => score y * A.density a y) μ) :
    mean (A.density b) < mean (A.density a) := by
  have hp (c : ℝ) (hc : 0 < c) (y : ℝ) (hy : 0 < y) : 0 < A.density c y :=
    div_pos (A.positive _ (mul_pos hc hy)) (by positivity)
  apply ordered hf hg hf' hg' (hp b (ha.trans hab)) (hp a ha)
  have e : (fun y => A.density a y/A.density b y) = (fun y => A.K (a*y)/A.K (b*y)) := by
    funext y
    exact div_div_div_cancel_right₀ (by positivity : √(1+y^2) ≠ 0) _ _
  rw [e]; exact A.ratio_strict ha hab


/-- The derivative of log G(x) - log G(x/4) is strictly positive.
The external analytic identity is x G'(x)/G(x) = mean(density(2/√x)). -/
theorem log_separation (hx : 0 < x) {G G' : ℝ → ℝ}
    (hi : ∀ t : ℝ, 0 < t → Integrable (A.density t) μ)
    (hj : ∀ t : ℝ, 0 < t → Integrable (fun y => score y * A.density t y) μ)
    (he : ∀ t : ℝ, 0 < t → t*G' t/G t = mean (A.density (2/√t))) :
    0 < G' x/G x - G' (x/4)/G (x/4)/4 := by
  have ha : 0 < 2/√x := by positivity
  have hb : 0 < 2/√(x/4) := by positivity
  have hg : 2/√x < 2/√(x/4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hs := A.strict ha hg (hi _ hb) (hi _ ha) (hj _ hb) (hj _ ha)
  rw [← he x hx,← he (x/4) (by positivity)] at hs
  exact pos_of_mul_pos_left (by
    rw [mul_div_assoc,mul_div_assoc] at hs
    linarith only [hs] : 0 < (G' x/G x - G' (x/4)/G (x/4)/4)*x) hx.le

end Kernel
end ModularTime.Gowdy.Nicholson
