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
    ∃ d : ℝ, d < 0 ∧ |d| ≤ π^2/16 ∧ Above (fun u => density u t) y d := by
  obtain ⟨a,_,ha,he,_⟩ := minimum ht hy
  have hc := hy.1
  have hp := hb.trans_le (lower ht (Ioo_subset_Icc_self hy))
  have hl : chord a/y ≤ symbol t y := by
    rw [he,action]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr hy.2).le)
  have hs : 0 < chord a := by
    rcases (chord_nonneg a).eq_or_lt with e|h
    · have hn : cos a = 1 := by unfold chord at e; linarith
      have hz : sin a = 0 := by nlinarith only [sin_sq_add_cos_sq a,congrArg (· ^ 2) hn]
      rw [hz,mul_zero] at ha
      have he' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hc.ne')
      rw [he',← e] at hb
      exact False.elim (lt_irrefl _ hb)
    exact h
  have hd := point_bound hc hp hl (upper ht (Ioo_subset_Icc_self hy)) ht hb
  refine ⟨-(chord a)^2/(4*y^2*symbol t y*chord t),?_,?_,
    fun u => (log (action a t u)-log (chord t))/chord t,?_,?_,?_⟩
  · exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (sq_pos_of_pos hs)) (by positivity)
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
  apply support_lip hc _ hx hy
  intro u hu
  obtain ⟨d,_,hd,ha⟩ := density_contact ht h hu
  exact ⟨d,hd,ha⟩

end ModularTime.Gowdy.HistoryReader.Shift
