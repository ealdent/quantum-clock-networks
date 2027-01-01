import ModularTime.AreaShiftArc

/-! A positive lower bound on the shift. Even a single history has a strict
discrete improvement over the leading continuous threshold. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open MeasureTheory Read

theorem correction_floor : (13:ℝ)/48 ≤ correction 0 := by
  have hx : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hh : density 0 ≤ᵐ[circle] (fun _ => (35:ℝ)/96) := by
    filter_upwards [circle_support] with t ht
    rw [density,symbol_zero]
    rcases (chord_nonneg t).eq_or_lt with e|h
    · rw [← e,div_zero]; norm_num
    exact log_majorant h (chord_le_arc t) (by rw [← pow_mul]; exact chord_quartic t)
      (arc_ratio (abs_le.mpr ⟨ht.1.le,ht.2⟩) h)
  have he := integral_mono_ae (density_int hx) (integrable_const _) hh
  simp only [integral_const,show circle.real univ=1 by simp [measureReal_def],one_smul] at he
  unfold correction
  linarith only [he]

theorem correction_range {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 < correction x ∧ correction x ≤ 1 := by
  have hm := correction_strict.monotoneOn
  refine ⟨(by norm_num : (0:ℝ)<13/48).trans_le (correction_floor.trans
    (hm (left_mem_Icc.mpr zero_le_one) h h.1)),?_⟩
  exact (hm h (right_mem_Icc.mpr zero_le_one) h.2).trans_eq correction_one

def linear (q y : ℝ) := π - π*correction y/q

variable {q : ℝ}

theorem linear_bound (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |linear q x-π| ≤ 4/q := by
  obtain ⟨h1,h2⟩ := correction_range hx
  rw [linear,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right pi_pos.le h2).trans
    pi_lt_four.le) hq.le

theorem linear_lip (hq : 0 < q) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    |linear q x-linear q y| ≤ (8/q)*|x-y| := by
  rw [linear,linear,sub_sub_sub_cancel_left,← sub_div,← mul_sub,abs_div,
    abs_mul,abs_of_pos hq,abs_of_pos pi_pos,abs_sub_comm (correction y)]
  have hh : π*(π^2/8) ≤ 8 := by
    have h := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 3
    linarith only [h]
  calc
    _ ≤ π*(π^2/8*|x-y|)/q := by gcongr; exact correction_lip hx hy
    _ ≤ (8/q)*|x-y| := by rw [← mul_assoc,div_mul_eq_mul_div]; gcongr

end ModularTime.Gowdy.HistoryReader.Shift
