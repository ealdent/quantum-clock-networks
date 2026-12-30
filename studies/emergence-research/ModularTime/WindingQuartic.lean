import ModularTime.WindingExact

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory

def silver : ℝ := (√2 - 1)/4

theorem silverAngle : 0 < C silver * S silver := by
  have h : 0 < silver ∧ silver < 1/4 := by
    unfold silver
    constructor <;> nlinarith [Pell.square,Real.sqrt_nonneg 2]
  have p := Real.pi_pos
  have a : 0 < 2*π*silver := by have := h.1; positivity
  have b : 2*π*silver < π/2 := by nlinarith [h.2]
  exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith,b⟩)
    (Real.sin_pos_of_pos_of_lt_pi a (by linarith))

theorem silverGap {B : ℝ} (h : 1 ≤ B) : separation silver B (1/(10*B)) := by
  intro q r hq hq'
  have hp : 0 < B := by linarith
  have id : 4*silver*q-r = √2*q - ((q+r:ℤ):ℝ) := by unfold silver; push_cast; ring
  rw [id]
  let y := ((q+r:ℤ):ℝ)
  by_contra! lo
  have sm : |√2*q-y| ≤ 1 := lo.le.trans ((div_le_one (by positivity)).mpr (by linarith))
  have b : |√2*q+y| ≤ 10*B := by
    rw [show √2*q+y = 2*√2*q-(√2*q-y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*√2)]
    have rr : √2 ≤ 3/2 := by nlinarith [Pell.square]
    linarith [mul_le_mul rr hq' (abs_nonneg _) (by norm_num)]
  have j : 1 ≤ |√2*q-y| * |√2*q+y| := by
    rw [← abs_mul]
    rw [show (√2*q-y)*(√2*q+y) = 2*(q:ℝ)^2-y^2 by
      linear_combination (q:ℝ)^2 * Pell.square]
    exact Pell.separated (q := q+r) hq
  exact not_lt.mpr (j.trans (mul_le_mul_of_nonneg_left b (abs_nonneg _)))
    ((lt_div_iff₀ (by positivity : 0 < 10*B)).mp lo)

theorem silverScale {B : ℝ} (h : 1 ≤ B) :
    Scale silver B (1/(10*B)) (1/(40960*B^2)) := by
  have hp : 0 < B := by linarith
  refine ⟨silverAngle,h,(div_le_one (by positivity)).mpr (by linarith),by positivity,?_,silverGap h⟩
  field_simp
  norm_num

theorem quarticLower {B u v d ε : ℝ} (h : 1 ≤ B) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (cover : ∀ᵐ f ∂μ, limited B u v d f)
    (a : |entry μ u| ≤ ε) (b : |entry μ v-C silver| ≤ ε)
    (c : |entry μ (v-u)-S silver| ≤ ε)
    (p : |entry μ d| ≤ 1/8) (q : |entry μ (d-u)| ≤ 1/8) :
    (C silver * S silver / 163840)^2 / 96 < ε * B^4 := by
  have hp : 0 < B := by linarith
  have y := five (silverScale h) a b c p q (w := fun _ => 0) (integrable_const _)
    (by simp) (by norm_num) (by filter_upwards [cover] with f z _; exact z)
  rw [← div_lt_iff₀ (by positivity : 0 < B^4)]
  refine lt_of_eq_of_lt ?_ y
  unfold tol
  field_simp
  ring

end ModularTime.Windings

