import ClockFlow.Pair

/-! A posteriori bounds on both coordinates of the unknown contact.
All inputs are in calibrated units, with the diagonal already removed. -/
noncomputable section
namespace ClockFlow.Calibration
variable {a h m m₀ b y r s f g F G ε η δ : ℝ}

def residual (r f h m₀ : ℝ) := ((2*r-f)/r^2 - (2*h-f*m₀))/2

theorem residual_eq (hr : r ≠ 0) (q : (1-r^2*m)*f = 2*r-r^2*(2*a)) :
    residual r f h m₀ = (a-h)-f*(m-m₀)/2 := by
  unfold residual
  field_simp
  linear_combination -q

theorem reading_error (hε : |F-f| ≤ ε) :
    |residual r f h m₀| ≤ |residual r F h m₀| + |m₀ - 1/r^2| * ε/2 := by
  have e : residual r f h m₀ = residual r F h m₀ - (m₀ - 1/r^2)*(F-f)/2 := by
    unfold residual
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (2 : ℝ) > 0)]
  gcongr

theorem parameter_bound (p : |(a-h)-f*(m-m₀)/2| ≤ ε)
    (q : |(a-h)-g*(m-m₀)/2| ≤ η) (ne : 0 < δ) (sep : δ ≤ |f-g|) :
    |m-m₀| ≤ 2*(ε+η)/δ := by
  have e := (abs_sub _ _).trans (add_le_add p q)
  rw [show (a-h)-f*(m-m₀)/2-((a-h)-g*(m-m₀)/2) = -(f-g)*(m-m₀)/2 by ring,
    abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (2 : ℝ) > 0)] at e
  rw [le_div_iff₀ ne]
  linarith [mul_le_mul_of_nonneg_right sep (abs_nonneg (m-m₀))]

theorem real_bound (p : |(a-h)-f*(m-m₀)/2| ≤ ε) (bnd : |m-m₀| ≤ η) :
    |a-h| ≤ ε + |f| * η/2 := by
  have t := abs_add_le ((a-h)-f*(m-m₀)/2) (f*(m-m₀)/2)
  rw [sub_add_cancel,abs_div,abs_mul,abs_of_pos (by norm_num : (2 : ℝ) > 0)] at t
  exact t.trans (add_le_add p (by gcongr))

theorem imaginary_bound (mdef : m = a^2+y^2) (target : m₀ = h^2+b^2)
    (hb : 0 < b) (u : |a-h| ≤ ε) (v : |m-m₀| ≤ η) :
    |(|y| - b)| ≤ (η+(2 * |h|+ε)*ε)/b := by
  have sum : |a+h| ≤ 2 * |h|+ε := by
    have t := abs_add_le (a-h) (2*h)
    rw [show a-h+2*h = a+h by ring,abs_mul,abs_of_pos (by norm_num : (2 : ℝ) > 0)] at t
    linarith
  have d := mul_le_mul sum u (abs_nonneg _) ((abs_nonneg _).trans sum)
  rw [← abs_mul,show (a+h)*(a-h) = a^2-h^2 by ring] at d
  have e := (abs_sub _ _).trans (add_le_add v d)
  rw [show m-m₀-(a^2-h^2) = (|y|-b)*(|y|+b) by
    rw [mdef,target,mul_comm (|y|-b),← sq_sub_sq, sq_abs]; ring,abs_mul,abs_of_pos (by positivity : 0 < |y|+b)] at e
  rw [le_div_iff₀ hb]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)) e

end ClockFlow.Calibration
