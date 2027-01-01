import TorusSharpPeakLimits

/-! # A strict overshoot and an attained global maximum after smearing -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory Filter Set
open scoped Topology Real
set_option maxHeartbeats 640000

variable {f : ℝ → ℝ} {C d R m : ℝ}

namespace Peak

/-- A bounded substitute for the positive part of the tilt exponent. -/
private def ramp (R x : ℝ) := min 1 (max 0 (2*(x-R)))

private theorem ramp_le {x : ℝ} (h : x ≤ R) : ramp R x = 0 := by
  rw [ramp,max_eq_left (by linarith),min_eq_right zero_le_one]

private theorem ramp_nn (R x : ℝ) : 0 ≤ ramp R x :=
  le_min zero_le_one (le_max_left _ _)

/-- On the left of R the rescaled density is at most its untilted value.
On the right every nonnegative excess has a linear lower bound. -/
private theorem tilt {t x y : ℝ} (ht : 0 ≤ t) (hy : R ≤ x → 0 ≤ y) :
    t * (ramp R x * y) - |y| ≤ Real.exp (t*(2*(x-R))) * y := by
  rcases le_total x R with h|h
  · rw [ramp_le h,zero_mul,mul_zero,zero_sub]
    have he : Real.exp (t*(2*(x-R))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))
    have hb := mul_le_mul_of_nonneg_right he (abs_nonneg y)
    have hh := neg_abs_le (Real.exp (t*(2*(x-R))) * y)
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hh
    linarith only [hb,hh]
  have hr : ramp R x ≤ 2*(x-R) :=
    (min_le_right _ _).trans_eq (max_eq_right (by linarith))
  refine (sub_le_self _ (abs_nonneg y)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hy h)
  exact (mul_le_mul_of_nonneg_left hr ht).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private theorem exponential (R t x : ℝ) :
    Real.exp (t*(2*(x-R))) * kernel x 0 =
      Real.exp (t^2/2 - 2*t*R) * kernel x t := by
  have e : t*(2*(x-R)) + -2 * (x-0/2)^2 =
      t^2/2 - 2*t*R + -2 * (x-t/2)^2 := by ring
  rw [kernel,kernel,mul_left_comm,mul_left_comm (Real.exp (t^2/2 - 2*t*R)),
    ← Real.exp_add,← Real.exp_add,e]

/-- A single positive value above the right tail floor produces positive
integrated slope after removing the common Gaussian and threshold factors. -/
theorem lower (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → d ≤ f x) (hm : R < m) (hb : d < f m) :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, ∀ t ≥ 0,
      t*A - B ≤ Real.exp (t^2/2 - 2*t*R) * (smear f t - d) := by
  let g (x : ℝ) := kernel x 0 * (f x - d)
  let b (x : ℝ) := ramp R x * g x
  have hg : Continuous g := by unfold g kernel; fun_prop
  have hr : Continuous (ramp R) := by unfold ramp; fun_prop
  have hc : Continuous b := hr.mul hg
  have hit (t : ℝ) : Integrable (fun x => kernel x t * (f x - d)) :=
    weighted (f:=fun x => f x - d) (hf.sub continuous_const)
      (C:=C+|d|) (fun x => (abs_sub _ _).trans (add_le_add_right (hC x) _)) t
  have hi : Integrable g := hit 0
  have hj : Integrable b := hi.bdd_mul hr.aestronglyMeasurable
    ⟨1,fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (ramp_nn R x)]; exact min_le_left _ _⟩
  have hpos (x : ℝ) (hx : R ≤ x) : 0 ≤ g x :=
    mul_nonneg (positive x 0).le (sub_nonneg.mpr (hR x hx))
  have hn : 0 ≤ b := by
    intro x
    rcases le_total x R with h|h
    · simp only [b,ramp_le h,zero_mul,Pi.zero_apply,le_refl]
    exact mul_nonneg (ramp_nn R x) (hpos x h)
  have hm' : 0 < b m :=
    mul_pos (lt_min one_pos (lt_max_of_lt_right (by linarith : 0 < 2*(m-R))))
      (mul_pos (positive m 0) (sub_pos.mpr hb))
  refine ⟨∫ x, b x, integral_pos_of_integrable_nonneg_nonzero hc hj hn hm'.ne',
    ∫ x, |g x|, ?_⟩
  intro t ht
  let c := Real.exp (t^2/2 - 2*t*R)
  have he : (∫ x, kernel x t * (f x - d)) = smear f t - d := by
    simp only [mul_sub,smear]
    rw [integral_sub (weighted hf hC t) ((integrable t).mul_const d),
      integral_mul_const,kernel_integral,one_mul]
  rw [← he,← integral_const_mul,← integral_sub (hj.const_mul t) hi.abs,← integral_const_mul]
  refine integral_mono ((hj.const_mul t).sub hi.abs) ((hit t).const_mul c) ?_
  intro x
  have hv := tilt ht (hpos x)
  dsimp only [g] at hv
  rw [← mul_assoc (Real.exp _),exponential,mul_assoc] at hv
  exact hv

end Peak

/-- The overshoot holds throughout a final half-line. It requires no
convergence hypothesis at either end. -/
theorem smear_overshoot (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → d ≤ f x) (hm : R < m) (hb : d < f m) :
    ∀ᶠ t in atTop, d < smear f t := by
  obtain ⟨A,hA,B,h⟩ := Peak.lower hf hC hR hm hb
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_gt_atTop (B/A)] with t ht ht'
  have hp := (sub_pos.mpr ((div_lt_iff₀ hA).mp ht')).trans_le (h t ht)
  exact sub_pos.mp (pos_of_mul_pos_right hp (Real.exp_pos _).le)

/-- A strict overshoot together with the two asymptotes forces a global
maximum at a finite coordinate. -/
theorem peak (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hp : Tendsto f atTop (𝓝 d)) (hn : Tendsto f atBot (𝓝 (-d))) (hd : 0 < d)
    (hR : ∀ x, R ≤ x → d ≤ f x) (hm : R < m) (hb : d < f m) :
    ∃ t₀ : ℝ, (∀ t, smear f t ≤ smear f t₀) ∧ d < smear f t₀ := by
  obtain ⟨x,hx⟩ := (smear_overshoot hf hC hR hm hb).exists
  obtain ⟨b,hb'⟩ := eventually_atTop.1
    ((smear_atTop hf hC hp).eventually (gt_mem_nhds hx))
  obtain ⟨a,ha⟩ := eventually_atBot.1
    ((smear_atBot hf hC hn).eventually (gt_mem_nhds ((neg_lt_self hd).trans hx)))
  have hi : x ∈ Icc (min a x) (max b x) := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨t₀,_,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hi⟩
    (smear_continuous hf hC).continuousOn
  refine ⟨t₀,?_,hx.trans_le (hmax hi)⟩
  intro t
  by_cases hl : a ≤ t
  · by_cases hr : t ≤ b
    · exact hmax ⟨(min_le_left _ _).trans hl,hr.trans (le_max_left _ _)⟩
    exact (hb' t (le_of_not_ge hr)).le.trans (hmax hi)
  exact (ha t (le_of_not_ge hl)).le.trans (hmax hi)

#print axioms Peak.lower
#print axioms smear_overshoot
#print axioms peak
end ADM.Quantum.Sharp
