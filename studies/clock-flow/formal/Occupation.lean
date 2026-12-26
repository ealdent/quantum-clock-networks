import ClockFlow.Slope

/-! Two-sided scalar tests control a squared discrepancy even close
to a small denominator, without cancellation across sites. -/
noncomputable section
namespace ClockFlow.Fine
open Real
variable {h z : ℝ}

def distance2 (h z : ℝ) := load2 h z / den (-|h|) z
def error (h z : ℝ) := √(distance2 h z)

theorem error_sq (h z : ℝ) : error h z ^ 2 = distance2 h z := by
  apply sq_sqrt
  unfold distance2 load2 den
  positivity

theorem slope_identity (p : 0 < z) (h : ℝ) :
    excess h z = 2*h^2*(3-load2 h z)/((1+z^2)*den h z*den (-h) z) := by
  have a := den_pos p h
  have b := den_pos p (-h)
  unfold excess
  field_simp
  unfold load2 den
  ring

theorem slope_sign (p : 0 < z) (g : load2 h z ≤ 1) :
    0 ≤ excess h z ∧ (excess h z = 0 ↔ h = 0) := by
  have a := den_pos p h
  have b := den_pos p (-h)
  have c : 0 < 3-load2 h z := by linarith
  rw [slope_identity p]
  refine ⟨by positivity,?_⟩
  simp [div_eq_zero_iff,a.ne',b.ne',c.ne',show 1+z^2 ≠ 0 by positivity]

theorem summed (p : 0 < z) (h : ℝ) :
    1/den h z + 1/den (-h) z = 2*(1+load2 h z)/(den h z*den (-h) z) := by
  have a := den_pos p h
  have b := den_pos p (-h)
  field_simp
  unfold den load2
  ring

theorem endpoint_bound (p : 0 < z) (g : load2 h z ≤ 1) :
    distance2 h z ≤ (1+2*z^2)*excess h z + 2*z^2 := by
  have a := den_pos p h
  have b := den_pos p (-h)
  let S := 1/den h z+1/den (-h) z
  have q : 1/den (-|h|) z ≤ S := by
    unfold S
    rcases le_total 0 h with x|x
    · rw [abs_of_nonneg x]
      exact le_add_of_nonneg_left (by positivity)
    rw [abs_of_nonpos x,neg_neg]
    exact le_add_of_nonneg_right (by positivity)
  have u : h^2*S ≤ (1+z^2)*excess h z := by
    unfold S
    rw [summed p,slope_identity p]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr g)]
  have v : S ≤ excess h z + 2 := by
    have r : 2/(1+z^2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold S excess
    linarith
  have k := mul_le_mul_of_nonneg_left q (show 0 ≤ load2 h z by unfold load2; positivity)
  unfold load2 at k
  unfold distance2 load2
  rw [← mul_div_assoc,mul_one] at k
  linarith [mul_le_mul_of_nonneg_left v (sq_nonneg z)]

theorem slope_converse (p : 0 < z) (_g : load2 h z ≤ 1) :
    excess h z ≤ 6 * distance2 h z := by
  have a := den_pos p h
  have b := den_pos p (-h)
  have c := den_pos p (-|h|)
  have u : den (-|h|) z ≤ den h z * den (-h) z := by
    rcases le_total 0 h with x|x
    · rw [abs_of_nonneg x]
      exact le_mul_of_one_le_left b.le (by unfold den; nlinarith)
    rw [abs_of_nonpos x,neg_neg]
    exact le_mul_of_one_le_right a.le (by unfold den; nlinarith)
  have v : den (-|h|) z ≤ (1+z^2)*den h z*den (-h) z := by
    rw [mul_assoc]
    exact u.trans (le_mul_of_one_le_left (mul_pos a b).le (by nlinarith))
  rw [slope_identity p,distance2,← mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_left (by unfold load2; positivity) c v)
  apply div_le_div_of_nonneg_right _ (c.le.trans v)
  unfold load2
  nlinarith [mul_nonneg (sq_nonneg h) (add_nonneg (sq_nonneg h) (sq_nonneg z))]

end ClockFlow.Fine
