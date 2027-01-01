import ModularTime.AreaEarlyImitation

/-! At x ≤ 1 the covariance width is comparable to 1 - log x,
including the crossover x=1. This controls the price when the
whole available band lies at small frequency-area products. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Cov
set_option maxHeartbeats 1450000

def widthFloor := min 1 (rawSlope 1)/2

theorem floor_pos : 0 < widthFloor :=
  half_pos (lt_min zero_lt_one (slope_pos _))

theorem response_neg {v : ℝ} (hv : 0 ≤ v) :
    rawSlope 1*v ≤ response (-v) ∧ response (-v) ≤ 1+v := by
  have hr := response_bound 0
  rw [exp_zero,one_mul] at hr
  have hp := response_pos 0
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv,neg_zero,mul_zero]
    constructor <;> linarith
  obtain ⟨hl,hu⟩ := response_secant (neg_lt_zero.mpr hv)
  rw [exp_zero,zero_sub,neg_neg] at hl
  rw [zero_sub,neg_neg] at hu
  have hs := slope_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (exp_pos (-v)).le)
    (exp_pos (-v)).le
  rw [slope_zero] at hs
  have hs' := hs.trans ((div_le_one pi_pos).mpr two_le_pi)
  constructor <;> linarith only [hl,hu,hr,hp,mul_le_mul_of_nonneg_right hs' hv.le]

theorem low_width {v : ℝ} (hv : 0 ≤ v) :
    widthFloor*(1+v) ≤ width (response (-v)) ∧ width (response (-v)) ≤ 2*(1+v) := by
  have h₁ := width_min (response (-v))
  have h₂ : response (-v) ≤ width (response (-v)) :=
    le_sqrt_of_sq_le (by linarith)
  have h₃ := (response_neg hv).1.trans h₂
  have h₄ : width (response (-v)) ≤ 1+response (-v) := by
    have h := response_pos (-v)
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  unfold widthFloor
  constructor
  · linarith only [h₁,h₃,min_le_left (1:ℝ) (rawSlope 1),
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (rawSlope 1)) hv]
  linarith only [h₄,(response_neg hv).2,hv]

theorem ratio_price {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : a ≤ b) :
    (axis (response (-(b+m)))).loss (axis (response (-(a+m)))) ≤
        (4/widthFloor)*((1+b)/(1+a)) := by
  have hp := floor_pos
  have hb' := ha.trans hb
  have h := axis_ratio (response_pos (-(a+m))).le
    (response_anti.antitone (neg_le_neg (add_le_add_right hb m)))
  refine h.trans ?_
  have h₁ := (low_width (add_nonneg ha hm)).1
  have h₂ := (low_width (add_nonneg hb' hm)).2
  have h₃ : 0 < widthFloor*(1+(a+m)) := by positivity
  apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
    h₃ h₁).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hb hm]

end ModularTime.Gowdy.Early
