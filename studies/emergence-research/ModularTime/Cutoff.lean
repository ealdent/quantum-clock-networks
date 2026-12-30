import ModularTime.PriceCurve

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
theorem gap_bounds {x : ℝ} (l : 0.76532719491383138 < x)
    (u : x < 0.76532719491383139) :
    2.541303494085258 < deficit 2 1 x ∧ deficit 2 1 x < 2.541303494085259 := by
  have h : 0 < x := by linarith
  unfold deficit
  have p : 1 / (0.76532719491383139:ℝ) < 1/x := one_div_lt_one_div_of_lt h u
  have q : 1/x < 1 / (0.76532719491383138:ℝ) := one_div_lt_one_div_of_lt (by norm_num) l
  constructor <;> linarith

theorem cubed :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ critical x = 0 ∧
      (∀ y, 0 < y → y < 1 → cost x ≤ cost y) ∧
      10.3748321547029^3 < cost x ∧ cost x < 10.3748321547030^3 := by
  obtain ⟨x,e,l,u⟩ := crit_root
  have p : 0 < x := by linarith
  have q : x < 1 := by linarith
  obtain ⟨a,b⟩ := gap_bounds l u
  refine ⟨x,p,q,e,fun _ => best p q e,?_⟩
  unfold cost
  rw [lt_div_iff₀ (sub_pos.mpr q),div_lt_iff₀ (sub_pos.mpr q)]
  have d := mul_le_mul (mul_le_mul_of_nonneg_left pi_gt_d20.le (show (0:ℝ) ≤ 2 by norm_num))
    (pow_le_pow_left₀ (by norm_num) a.le 4) (by positivity) (by positivity)
  have f := mul_le_mul (mul_le_mul_of_nonneg_left pi_lt_d20.le (show (0:ℝ) ≤ 2 by norm_num))
    (pow_le_pow_left₀ (gap_pos p q).le b.le 4) (by positivity) (by positivity)
  constructor <;> linarith

theorem brackets {t : ℝ} (lo : 10.3748321547029^3 < t^3)
    (hi : t^3 < 10.3748321547030^3) :
    (1.48211887924 < t/7 ∧ t/7 < 1.48211887925) ∧
    (2.07496643094 < t/5 ∧ t/5 < 2.07496643095) := by
  have p : 0 < t := by
    by_contra! n
    linarith [mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg t)]
  have l := (pow_lt_pow_iff_left₀ (by norm_num) p.le (by decide : 3 ≠ (0:ℕ))).mp lo
  have r := (pow_lt_pow_iff_left₀ p.le (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp hi
  constructor <;> constructor <;> linarith
end
end ModularTime.Zoom
