import ModularTime.ShortConstants
import Mathlib.Analysis.Real.Pi.Bounds

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
variable {s x y u v b : ℝ}

def deficit (u v s : ℝ) := u-v*s+v^2/s

theorem maximize (h : 0 < s) (u v : ℝ) :
    IsGreatest {y : ℝ | ∃ b : ℝ, y = u-s*v+2*b*v-s*b^2} (deficit u v s) := by
  refine ⟨⟨v/s,by unfold deficit; field_simp; ring⟩,?_⟩
  rintro y ⟨b,rfl⟩
  unfold deficit
  field_simp
  linarith [sq_nonneg (s*b-v)]

def cost (s : ℝ) := 2*π * deficit 2 1 s ^ 4 / (1-s)
def critical (s : ℝ) := 3*s^3-2*s^2+5*s-4

theorem crit_mono : StrictMono critical := by
  intro x y h
  have p : 0 < 3*(x^2+x*y+y^2)-2*(x+y)+5 := by
    nlinarith [sq_nonneg (3*x+3*y-2),sq_nonneg x,sq_nonneg y]
  unfold critical
  linarith [mul_pos (sub_pos.mpr h) p]

theorem crit_root : ∃ x, critical x = 0 ∧
    0.76532719491383138 < x ∧ x < 0.76532719491383139 := by
  have p : Continuous critical := by unfold critical;fun_prop
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    p.continuousOn (show (0:ℝ) ∈ Set.Icc (critical 0) (critical 1) by
      norm_num [critical,Set.mem_Icc])
  refine ⟨x,e,crit_mono.lt_iff_lt.mp ?_,crit_mono.lt_iff_lt.mp ?_⟩
  · rw [e];norm_num [critical]
  rw [e];norm_num [critical]

theorem gap_pos (l : 0 < x) (h : x < 1) : 0 < deficit 2 1 x := by
  unfold deficit
  linarith [show 0 < (1:ℝ)^2/x by positivity]

theorem tangent (l : 0 < x) (h : x < 1) (p : 0 < y) (e : critical x = 0) :
    deficit 2 1 x * ((3+(1-y)/(1-x))/4) ≤ deficit 2 1 y := by
  have u : 0 < 1-x := by linarith
  have w : deficit 2 1 x * ((3+(1-y)/(1-x))/4) =
      deficit 2 1 x - (1+1/x^2)*(y-x) := by
    unfold critical at e
    unfold deficit
    field_simp
    linear_combination (x-y)*e
  rw [w]
  unfold deficit
  field_simp
  linarith [sq_nonneg (x-y)]

theorem fourth (p : 0 < x) : x ≤ ((3+x)/4)^4 := by
  linarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x^2+14*x+81 by positivity)]

theorem best (l : 0 < x) (h : x < 1) (e : critical x = 0)
    (p : 0 < y) (q : y < 1) : cost x ≤ cost y := by
  have v : 0 < (1-y)/(1-x) := div_pos (sub_pos.mpr q) (sub_pos.mpr h)
  have a := mul_le_mul_of_nonneg_left (fourth v) (show 0 ≤ (deficit 2 1 x)^4 by positivity)
  rw [← mul_pow] at a
  have b := a.trans (pow_le_pow_left₀
    (mul_nonneg (gap_pos l h).le (by positivity)) (tangent l h p e) 4)
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr h)] at b
  unfold cost
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr q)]
  linarith [mul_le_mul_of_nonneg_left b pi_pos.le]
end
end ModularTime.Zoom
