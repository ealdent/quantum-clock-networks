import QuantumTest

/-! # Sharp bound on the probability difference for one fixed event -/
noncomputable section
namespace ADM.Binary
open scoped InnerProductSpace
set_option maxHeartbeats 970000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : E →ₗ[ℂ] E} {x y : E} {d : ℝ}

theorem bias_ineq (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : (⟪x,y⟫_ℂ).re = d) (r : ℝ) :
    2*r*(prob A x-prob A y) ≤ 1+d+(1-d)*r^2 := by
  have hu := (h (blend (1+r) (1-r) x y)).2
  have hl := (h (blend (1-r) (1+r) x y)).1
  rw [blend_norm hx hy,hd,blend_prob] at hu
  rw [blend_prob] at hl
  linear_combination hu / 2 + hl / 2

theorem real_bias (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : (⟪x,y⟫_ℂ).re = d) : (prob A x-prob A y)^2 ≤ 1-d^2 := by
  have hdist := norm_sub_sq (𝕜 := ℂ) x y
  change ‖x-y‖^2 = ‖x‖^2 - 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 at hdist
  rw [hx,hy,hd] at hdist
  rcases lt_or_eq_of_le (show d ≤ 1 by nlinarith [sq_nonneg ‖x-y‖]) with hl|he
  · have hp := sub_pos.mpr hl
    have hh := bias_ineq h hx hy hd ((prob A x-prob A y)/(1-d))
    field_simp at hh
    nlinarith
  · have heq : x = y := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖x-y‖ = 0))
    simp [heq,he]

theorem bias_sq (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (prob A x-prob A y)^2 ≤ 1-‖⟪x,y⟫_ℂ‖^2 := by
  obtain ⟨a,ha,he⟩ := align x y
  have he' : (⟪x,a • y⟫_ℂ).re = ‖⟪x,y⟫_ℂ‖ := by rw [he,Complex.ofReal_re]
  have hp := real_bias h hx (by rw [norm_smul,ha,hy,one_mul] : ‖a • y‖ = 1) he'
  rwa [phase_prob _ ha] at hp

theorem bias (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |prob A x - prob A y| ≤ Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bias_sq h hx hy)

def risk (A : E →ₗ[ℂ] E) (x y : E) := (1 - prob A x + prob A y)/2

theorem lower (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1-Real.sqrt (1-‖⟪x,y⟫_ℂ‖^2))/2 ≤ risk A x y := by
  unfold risk
  linarith [(le_abs_self _).trans (bias h hx hy)]

theorem positive_risk (h : Effect A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : 0 < ‖⟪x,y⟫_ℂ‖) : 0 < risk A x y := by
  apply lt_of_lt_of_le _ (lower h hx hy)
  have hl : Real.sqrt (1-‖⟪x,y⟫_ℂ‖^2) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  linarith

#print axioms bias_sq
#print axioms bias
#print axioms lower
#print axioms positive_risk
end ADM.Binary
