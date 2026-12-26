import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact scalar optimization for a clock-order comparison on an
energy budget. The zero-cost option is a separate vacuum component. -/
noncomputable section
namespace ClockFlow.Return
open Real Set
variable {a z : ℝ}

def bill (a z : ℝ) := √(a^2+z^2)
def score (a z : ℝ) := (1-cos z) / bill a z

theorem bill_pos (h : 0 < a) (z : ℝ) : 0 < bill a z := by
  unfold bill
  positivity

theorem small (h : 0 < a) (u : 0 ≤ z) (v : z ≤ π/2) :
    score a z ≤ score a (π/2) := by
  have d : 0 < π/2 := by positivity
  rw [score,score,cos_pi_div_two,sub_zero,div_le_div_iff₀ (bill_pos h _) (bill_pos h _),one_mul]
  have m := one_sub_mul_le_cos u v
  apply le_trans (mul_le_mul_of_nonneg_right (show 1-cos z ≤ 2/π*z by linarith)
    (bill_pos h (π/2)).le)
  rw [show 2/π*z = z/(π/2) by field_simp, div_mul_eq_mul_div, div_le_iff₀ d]
  unfold bill
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u v 2) (sq_nonneg a)]

theorem large (h : 0 < a) (u : π ≤ z) : score a z ≤ score a π := by
  have j : bill a π ≤ bill a z :=
    sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ pi_pos.le u 2) _)
  unfold score
  rw [cos_pi]
  rw [div_le_div_iff₀ (bill_pos h _) (bill_pos h _)]
  nlinarith [mul_nonneg (show 0 ≤ 1+cos z by linarith [neg_one_le_cos z]) (bill_pos h π).le]

theorem peak (h : 0 < a) :
    ∃ x ∈ Icc (π/2) π, 1 ≤ 1-cos x ∧ ∀ z, score a z ≤ score a x := by
  have c : Continuous (score a) :=
    (continuous_const.sub continuous_cos).div (by unfold bill; fun_prop)
      (fun x => (bill_pos h x).ne')
  have k : π/2 ≤ π := by linarith [pi_pos]
  obtain ⟨x,hx,b⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr k) c.continuousOn
  have v := cos_le_cos_of_nonneg_of_le_pi (by positivity : (0:ℝ) ≤ π/2) hx.2 hx.1
  rw [cos_pi_div_two] at v
  refine ⟨x,hx,by linarith,fun z => ?_⟩
  rw [show score a z = score a |z| by simp [score,bill,cos_abs]]
  rcases le_total |z| (π/2) with l|l
  · exact (small h (abs_nonneg _) l).trans (b (left_mem_Icc.mpr k))
  rcases le_total |z| π with r|r
  · exact b ⟨l,r⟩
  exact (large h r).trans (b (right_mem_Icc.mpr k))

theorem lottery {r e b f : ℝ} (g : 0 ≤ e) (k : 0 < b) (d : 1 ≤ f) (p : r = f/b) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w*b ≤ e ∧ 1-w*f = max 0 (1-e*r) := by
  have y : 0 < f := by linarith
  rw [p,← mul_div_assoc]
  by_cases u : e*f ≤ b
  · refine ⟨e/b,by positivity,(div_le_one k).mpr (by nlinarith),?_,?_⟩
    · rw [div_mul_cancel₀ _ k.ne']
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one k).mpr u)),div_mul_eq_mul_div]
  · refine ⟨1/f,by positivity,(div_le_one y).mpr d,?_,?_⟩
    · rw [one_div,inv_mul_eq_div,div_le_iff₀ y]
      exact le_of_not_ge u
    rw [div_mul_cancel₀ _ y.ne',sub_self,max_eq_left (sub_nonpos.mpr
      ((le_div_iff₀ k).mpr (by linarith)))]

end ClockFlow.Return
