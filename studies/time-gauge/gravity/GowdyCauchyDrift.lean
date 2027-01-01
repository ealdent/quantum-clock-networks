import GowdyCauchyGradient

/-!
# A lower bound for the accumulated geometric response

A large spatial gradient at one fixed positive slice forces a large
change of the spatial integral of γ on every nondegenerate compact
positive interval. The interval need not contain the observed slice.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set MeasureTheory Real Filter
set_option maxHeartbeats 770000

variable {d : Data} {φ γ : Field} {t u a b c : ℝ}

theorem total_integrable {f : Field} (hf : ContinuousOn f halfPlane) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => total f u 0) volume a b := by
  have hi : Integrable f ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    have hd : IntegrableOn f (Icc a b ×ˢ Icc 0 (2*π)) (volume.prod volume) :=
      (hf.mono (fun _ hz => ha.trans_le hz.1.1)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact hd.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp only [total,zero_add,intervalIntegral.integral_of_le (show 0 ≤ 2*π by positivity)]
  exact hi.integral_prod_left

theorem total_energy_nonneg (φ : Field) (ht : 0 < t) :
    0 ≤ total (energy φ) t 0 := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro x _
  simp only [energy]
  positivity

theorem energy_comparison (hf : Smooth2 φ) (hw : Solves φ) (hp : Periodic φ)
    (ht : 0 < t) (hu : 0 < u) (hat : a ≤ t) (hau : a ≤ u) (htb : t ≤ b) (hub : u ≤ b) :
    a/b * total (energy φ) t 0 ≤ total (energy φ) u 0 := by
  have h₁ := total_energy_nonneg φ ht
  have h₂ := total_energy_nonneg φ hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (ht.trans_le htb),mul_comm _ b]
  rcases le_total t u with h|h
  · have he := up_total_mono hf hw hp ht h 0
    simp only [total,up,intervalIntegral.integral_const_mul] at he
    exact le_trans (mul_le_mul_of_nonneg_right hat h₁)
      (le_trans he (mul_le_mul_of_nonneg_right hub h₂))
  · have he := down_total_mono hf hw hp hu h 0
    simp only [total,down,intervalIntegral.integral_neg,intervalIntegral.integral_div,neg_le_neg_iff] at he
    have hc := (div_le_div_iff₀ ht hu).mp he
    rw [mul_comm _ u,mul_comm _ t] at hc
    exact le_trans (mul_le_mul_of_nonneg_right hau h₁)
      (le_trans hc (mul_le_mul_of_nonneg_right htb h₂))

theorem Trace.energy_lower (h : Trace d t φ) (hf : Smooth2 φ) (ht : 0 < t) :
    t/2 * gradientPower d ≤ total (energy φ) t 0 := by
  have hc : Continuous (fun x => deriv d.g x ^ 2) :=
    (d.g2.continuous_deriv (by norm_num)).pow 2
  rw [gradientPower,← intervalIntegral.integral_const_mul,total,zero_add]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul hc).intervalIntegrable _ _)
    ((space_cont hf.energy_smooth.cont ht).intervalIntegrable _ _) ?_
  intro x _
  simp only [energy,h.dx_eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

def driftWeight (t a b : ℝ) := (b-a) * (min a t / max b t) * (t/2)

theorem driftWeight_pos (ht : 0 < t) (ha : 0 < a) (hab : a < b) :
    0 < driftWeight t a b := by
  unfold driftWeight
  have := sub_pos.mpr hab
  positivity

theorem Development.drift (h : Development d t c φ γ) (ha : 0 < a) (hab : a < b) :
    total γ b 0 - total γ a 0 = ∫ u in a..b, total (energy φ) u 0 := by
  have hg : Smooth1 γ := fun p hp => (h.potential.at_point p hp).of_le (by norm_num)
  rw [total_difference hg ha (ha.trans hab)]
  apply intervalIntegral.integral_congr
  intro u hu
  have hp := time_pos ha (ha.trans hab) hu
  apply intervalIntegral.integral_congr
  intro x _
  exact (h.reduced (u,x) hp).2.1

theorem Development.drift_lower (h : Development d t c φ γ) (ht : 0 < t)
    (ha : 0 < a) (hab : a < b) :
    driftWeight t a b * gradientPower d ≤ total γ b 0 - total γ a 0 := by
  rw [h.drift ha hab]
  have e := h.trace.energy_lower h.field ht
  calc
    _ ≤ (b-a) * (min a t / max b t * total (energy φ) t 0) := by
      rw [driftWeight,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left e (by positivity)) (sub_pos.mpr hab).le
    _ = ∫ _ in a..b, min a t / max b t * total (energy φ) t 0 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (total_integrable h.field.energy_smooth.cont ha hab.le)
      intro u hu
      exact energy_comparison h.field h.wave h.periodic ht (ha.trans_le hu.1)
        (min_le_right _ _) ((min_le_left _ _).trans hu.1) (le_max_right _ _) (hu.2.trans (le_max_left _ _))

#print axioms total_integrable
#print axioms total_energy_nonneg
#print axioms energy_comparison
#print axioms Trace.energy_lower
#print axioms driftWeight_pos
#print axioms Development.drift
#print axioms Development.drift_lower
end ADM.Gowdy.Cauchy
