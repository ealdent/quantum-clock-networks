import ModularTime.AreaPrice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Closed form when only the common gain is unknown. In the small gap
limit the nuisance direction projects out the weighted mean log slope. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

def plus (w ℓ : ι → ℝ) := ∑ i, w i*exp (ℓ i/2)
def minus (w ℓ : ι → ℝ) := ∑ i, w i*exp (-(ℓ i/2))
def perfect (w ℓ : ι → ℝ) := 2*√(plus w ℓ * minus w ℓ) - 2*∑ i, w i

theorem split_bill (w ℓ : ι → ℝ) (c : ℝ) :
    bill w ℓ 0 c = plus w ℓ / exp (c/2) + minus w ℓ * exp (c/2) - 2*∑ i, w i := by
  unfold bill plus minus
  rw [div_eq_mul_inv,sum_mul,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold toll box
  rw [Pi.zero_apply,sub_zero,max_eq_left (abs_nonneg _),
    show |ℓ i-c|/2 = |(ℓ i-c)/2| by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)],Real.cosh_abs]
  rw [Real.cosh_eq,sub_div,neg_sub,Real.exp_sub,Real.exp_sub,Real.exp_neg]
  ring

theorem center [Nonempty ι] (hw : ∀ i, 0 < w i) (ℓ : ι → ℝ) :
    (∀ c, perfect w ℓ ≤ bill w ℓ 0 c) ∧
    bill w ℓ 0 (log (plus w ℓ / minus w ℓ)) = perfect w ℓ := by
  have ha : 0 < plus w ℓ := sum_pos (fun i _ => mul_pos (hw i) (exp_pos _)) univ_nonempty
  have hb : 0 < minus w ℓ := sum_pos (fun i _ => mul_pos (hw i) (exp_pos _)) univ_nonempty
  have hx := Real.sq_sqrt (mul_pos ha hb).le
  constructor
  · intro c
    rw [split_bill]
    unfold perfect
    apply sub_le_sub_right
    have hz := exp_pos (c/2)
    apply le_of_mul_le_mul_right _ hz
    rw [add_mul,div_mul_cancel₀ _ hz.ne']
    apply le_of_mul_le_mul_left _ hb
    linarith only [hx,sq_nonneg (√(plus w ℓ * minus w ℓ)-minus w ℓ * exp (c/2))]
  · rw [split_bill,Real.exp_half,Real.exp_log (div_pos ha hb)]
    unfold perfect
    have hy : 0 < √(plus w ℓ / minus w ℓ) := by positivity
    have hz : minus w ℓ * √(plus w ℓ / minus w ℓ) = √(plus w ℓ * minus w ℓ) := by
      rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
      have hp : 0 < √(minus w ℓ) := by positivity
      field_simp
      rw [Real.sq_sqrt hb.le]
    rw [← hz]
    congr 1
    field_simp
    rw [Real.sq_sqrt (div_pos ha hb).le]
    field_simp
    ring

theorem weighted_squares (w u : ι → ℝ) (c : ℝ) :
    (∑ i, w i*(u i-c)^2) =
    (∑ i, w i*(u i)^2) - 2*c*(∑ i, w i*u i) + c^2*(∑ i, w i) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem projection (w u : ι → ℝ) (hw : 0 < ∑ i, w i) (c : ℝ) :
    (∑ i, w i*(u i-c)^2) =
      ((∑ i, w i*(u i)^2) - (∑ i, w i*u i)^2/(∑ i, w i)) +
      (∑ i, w i) * (c-(∑ i, w i*u i)/(∑ i, w i))^2 := by
  rw [weighted_squares]
  field_simp
  ring

theorem penalty (p : ℝ) (hp : 3 < p) :
    (1/(p-3)-(1/(p-1))^2/(1/(p+1))) / (1/(p-3)) = 4/(p-1)^2 := by
  have h₁ : 0 < p-1 := by linarith
  have h₂ : 0 < p-3 := by linarith
  have h₃ : 0 < p+1 := by linarith
  field_simp
  ring

end ModularTime.Gowdy.Cov
