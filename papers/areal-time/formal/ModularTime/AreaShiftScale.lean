import ModularTime.AreaShiftPrice

/-! The speed to angular displacement conversion and the change it induces
in the target. The estimate includes arbitrarily small speeds. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def beta (q B : ℝ) := 2*q*sin (min B (π/2)/2)
def endChord (q : ℝ) := 2*q*sin (π/(2*(q+1)))

variable {q B u v : ℝ}

theorem cap (h : 16 ≤ q) : endChord q ≤ π := by
  have hp : 0 < q := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (sin_le (by positivity :
    0 ≤ π/(2*(q+1)))) (by positivity : 0 ≤ 2*q))
  field_simp
  linarith [pi_pos]

theorem small (h : 16 ≤ q) : π/q ≤ π/2 := by
  have hp : 0 < q := by linarith
  apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
  linarith

theorem off (h : 16 ≤ q) (hh : π/q ≤ B) : endChord q ≤ beta q B := by
  have hp : 0 < q := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*q)
  apply sin_le_sin_of_le_of_le_pi_div_two
  · exact le_trans (by linarith [pi_pos]) (by positivity : 0 ≤ π/(2*(q+1)))
  · linarith [min_le_right B (π/2),pi_pos]
  rw [mul_comm 2,← div_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (div_le_div_of_nonneg_left pi_pos.le hp (by linarith : q ≤ q+1)).trans
    (le_min hh (small h))

theorem step_error (h : 16 ≤ q) (hb : 0 ≤ B) (hh : B ≤ π/q) :
    0 ≤ beta q B ∧ beta q B ≤ q*B ∧ q*B-beta q B ≤ 4/q^2 := by
  have hp : 0 < q := by linarith
  have hl := hh.trans (small h)
  rw [beta,min_eq_left hl]
  have hg : 0 ≤ B/2 := by positivity
  refine ⟨mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hg
    (by linarith [pi_pos])),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (sin_le hg) hp.le]
  apply le_trans (b := q*(π/q)^3/24)
  · linarith only [mul_le_mul_of_nonneg_left (sine_lower hg) hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hh 3) hp.le]
  field_simp
  linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 3]

theorem target_off (h : 16 ≤ q) (hh : π/q ≤ B) : target q (q*B) = 0 := by
  have hp : 0 < q := by linarith
  have ht : π ≤ q*B := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hh
  have hn := (correction_range (split_param (pi_pos.le.trans ht))).1
  unfold target fraction
  apply max_eq_left
  apply sub_nonpos.mpr
  apply le_trans _ ht
  field_simp
  linarith only [hn]

end ModularTime.Gowdy.HistoryReader.Shift
