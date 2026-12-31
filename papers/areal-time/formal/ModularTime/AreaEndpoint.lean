import ModularTime.AreaCenter

/-! For the elementary reference the least costly interval of a fixed
width ends at the largest allowed label, even with relative power errors. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 900000

variable {a b d x y : ℝ}
def shift (a d x : ℝ) := log (1 + d/(a+x))/2

theorem shift_diff (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    shift a d x - shift b d x = log (1+d*(b-a)/((a+x)*(b+x+d)))/2 := by
  unfold shift
  rw [← sub_div,← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

theorem shift_order (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hy : x ≤ y) :
    |shift a d y - shift b d y| ≤ |shift a d x - shift b d x| := by
  have hb := ha.trans_le hab
  have hy0 := hx.trans hy
  have hn := sub_nonneg.mpr hab
  rw [shift_diff ha hb hd hx, shift_diff ha hb hd hy0]
  have nn (z : ℝ) (hz : 0 ≤ z) :
      0 ≤ log (1+d*(b-a)/((a+z)*(b+z+d)))/2 := by
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
  rw [abs_of_nonneg (nn y hy0),abs_of_nonneg (nn x hx)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  gcongr

theorem endpoint {ι : Type*} [Fintype ι] [Nonempty ι] {a w : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hy : x ≤ y) (h : ι → ℝ) (c : ℝ) :
    ∃ z : ℝ, bill w (fun i => shift (a i) d y) h z ≤
      bill w (fun i => shift (a i) d x) h c := by
  apply contract hw _ c h
  intro i j
  rcases le_total (a i) (a j) with hij|hji
  · exact shift_order (ha i) hij hd hx hy
  · rw [abs_sub_comm,abs_sub_comm (shift (a i) d x)]
    exact shift_order (ha j) hji hd hx hy

end ModularTime.Gowdy.Cov
