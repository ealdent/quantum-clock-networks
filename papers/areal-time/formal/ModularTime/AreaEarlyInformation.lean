import ModularTime.AreaEarlyScore

/-! A finite, strictly positive information integral and its exact
dependence on the unknown displacement of the log-area window. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter MeasureTheory Topology
set_option maxHeartbeats 1400000

def information (x : ℝ) := sensitivity (log x)^2
def total := ∫ x in Ioi (0:ℝ), information x

theorem information_pos (x : ℝ) : 0 < information x := pow_pos (sensitivity_pos _) _

theorem information_bound {x : ℝ} (hx : 0 < x) :
    information x ≤ ((2/π)^2+(4/π)^2)*(1/(1+x^2)) := by
  obtain ⟨h₀,h₁⟩ := sensitivity_bound (log x)
  rw [exp_log hx] at h₁
  have h := sensitivity_pos (log x)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),information]
  linarith only [pow_le_pow_left₀ h.le h₀ 2,
    pow_le_pow_left₀ (mul_pos hx h).le h₁ 2]

theorem information_int : IntegrableOn information (Ioi 0) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a:=(0:ℝ))
    (fun x _ => hasDerivAt_arctan x) (fun x _ => by positivity)
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hm : Measurable information :=
    (sensitivity_cont.measurable.comp measurable_log).pow_const (2:ℕ)
  apply (hi.const_mul ((2/π)^2+(4/π)^2)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [norm_eq_abs,abs_of_pos (information_pos x)]
  exact information_bound hx

theorem total_pos : 0 < total := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (information_pos x).le)
    information_int).mpr
  have he : Function.support information = univ :=
    eq_univ_of_forall fun x => (information_pos x).ne'
  rw [he,Measure.restrict_apply_univ,volume_Ioi]
  exact ENNReal.zero_lt_top

theorem total_shift (u : ℝ) :
    (∫ y in Ioi (0:ℝ), sensitivity (u + log y)^2) = exp (-u)*total := by
  calc
    _ = ∫ y in Ioi (0:ℝ), information (exp u*y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      rw [information,log_mul (exp_pos u).ne' (ne_of_gt hy),log_exp]
    _ = _ := by
      rw [integral_comp_mul_left_Ioi information 0 (exp_pos u),mul_zero,
        smul_eq_mul,exp_neg,total]

theorem shift_anti : StrictAnti (fun u => ∫ y in Ioi (0:ℝ), sensitivity (u + log y)^2) := by
  intro a b hab
  dsimp only
  rw [total_shift,total_shift]
  exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (neg_lt_neg hab)) total_pos

end ModularTime.Gowdy.Early
