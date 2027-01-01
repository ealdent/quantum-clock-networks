import ModularTime.AreaShiftEnds

/-! A Lipschitz integrand on the full parameter interval, uniformly in the
angle. At zero angle we set the integrand to zero for integration. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def density (y t : ℝ) := (log (symbol t y)-log (chord t))/chord t

variable {t y : ℝ}

theorem density_contact (ht : |t| ≤ π) (hb : 0 < chord t) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℝ, |d| ≤ π^2/16 ∧ Above (fun u => density u t) y d := by
  obtain ⟨a,_,ha,he,_⟩ := minimum ht hy
  have hc := hy.1
  have hp := hb.trans_le (lower ht (Ioo_subset_Icc_self hy))
  have hl : chord a/y ≤ symbol t y := by
    rw [he,action]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr hy.2).le)
  have hd := point_bound hc hp hl (upper ht (Ioo_subset_Icc_self hy)) ht hb
  refine ⟨-(chord a)^2/(4*y^2*symbol t y*chord t),?_,
    fun u => (log (action a t u)-log (chord t))/chord t,?_,?_,?_⟩
  · rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]
    exact hd
  · rw [he]
    have hn := hp.trans_eq he
    convert (((price_deriv hc hy.2 ha).log hn.ne').sub_const (log (chord t))).div_const
      (chord t) using 1
    ring
  · simp only [density,he]
  intro u hu
  exact div_le_div_of_nonneg_right (sub_le_sub
    (log_le_log (hb.trans_le (lower ht (Ioo_subset_Icc_self hu))) (symbol_le ht hu a))
    le_rfl) hb.le

theorem density_lip (ht : |t| ≤ π) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |density x t-density y t| ≤ π^2/16 * |x-y| := by
  rcases (chord_nonneg t).eq_or_lt with e|h
  · simp only [density,← e,div_zero,sub_zero,abs_zero]
    positivity
  have hc : ContinuousOn (fun u => density u t) (Icc 0 1) :=
    (((symbol_cont ht).log fun _ hu => (h.trans_le (lower ht hu)).ne').sub
      continuousOn_const).div_const _
  exact support_lip hc (fun _ hu => density_contact ht h hu) hx hy

end ModularTime.Gowdy.HistoryReader.Shift
