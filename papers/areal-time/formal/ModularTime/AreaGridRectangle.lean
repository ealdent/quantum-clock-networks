import ModularTime.AreaGridLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Two orders of integration over angle and radius. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set
set_option maxHeartbeats 1450000

def slope (r t : ℝ) := 4*sin t/denom r t
def turn (r t : ℝ) := 4*arctan (r*sin t/(1+r*cos t))
def integralLog (B t : ℝ) := ∫ r in Ioc 0 B, logKernel r t

variable {r B t : ℝ}

theorem angular_derivative (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (logKernel r) (slope r t) t := by
  have h0 := hr.1
  have hd := denom_pos ⟨h0.le,hr.2⟩ t
  have h : HasDerivAt (denom r) (2*r*(-sin t)) t :=
    (((hasDerivAt_cos t).const_mul (2*r)).const_add 1).add_const _
  unfold logKernel potential
  convert ((((h.log hd.ne').const_sub (2*log (1+r))).const_mul 2).div_const r) using 1
  unfold slope
  field_simp
  ring

theorem angular_formula (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    (∫ x in Ioc 0 t, slope r x) = logKernel r t := by
  have h0 := hr.1
  have hc : ContinuousOn (slope r) (Icc 0 t) := by
    unfold slope
    exact ContinuousOn.div (by fun_prop) (by unfold denom; fun_prop)
      (fun x _ => (denom_pos ⟨h0.le,hr.2⟩ x).ne')
  rw [primitive (g := logKernel r) ht (fun x _ => angular_derivative hr x) hc]
  have he : denom r 0 = (1+r)^2 := by unfold denom; rw [cos_zero]; ring
  simp [logKernel,potential,he,log_pow]

theorem offset_pos (hr : r ∈ Ico (0:ℝ) 1) (t : ℝ) : 0 < 1+r*cos t := by
  nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hr.1,hr.2]

theorem turn_derivative (hr : r ∈ Ico (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x => turn x t) (slope r t) r := by
  have hd := denom_pos hr t
  have hp := offset_pos hr t
  have hn := (hasDerivAt_id' r).mul_const (sin t)
  have ht := ((hasDerivAt_id' r).mul_const (cos t)).const_add 1
  unfold turn
  convert ((hn.div ht hp.ne').arctan).const_mul 4 using 1
  unfold slope
  simp only [Pi.div_apply]
  field_simp
  unfold denom
  linear_combination r^2 * sin t * sin_sq_add_cos_sq t

theorem turn_formula (hB : B ∈ Ico (0:ℝ) 1) (t : ℝ) :
    (∫ r in Ioc 0 B, slope r t) = turn B t := by
  have hb (r) (hr : r ∈ Icc (0:ℝ) B) : r ∈ Ico (0:ℝ) 1 :=
    ⟨hr.1,hr.2.trans_lt hB.2⟩
  have hc : ContinuousOn (fun r => slope r t) (Icc 0 B) := by
    unfold slope
    exact ContinuousOn.div (by fun_prop) (by unfold denom; fun_prop)
      (fun r hr => (denom_pos (hb _ hr) t).ne')
  rw [primitive (g := fun r => turn r t) hB.1 (fun r hr => turn_derivative (hb _ hr) t) hc]
  simp [turn]

theorem rectangle (hB : B ∈ Ico (0:ℝ) 1) (ht : 0 ≤ t) :
    integralLog B t = ∫ x in Ioc 0 t, turn B x := by
  have hi : Integrable (Function.uncurry slope) ((volume.restrict (Ioc 0 B)).prod
      (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry slope) (Icc 0 B ×ˢ Icc 0 t) := by
      unfold Function.uncurry slope
      exact ContinuousOn.div (by fun_prop) (by unfold denom; fun_prop)
        (fun z hz => (denom_pos ⟨hz.1.1,hz.1.2.trans_lt hB.2⟩ z.2).ne')
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold integralLog
  calc
    _ = ∫ r in Ioc 0 B, ∫ x in Ioc 0 t, slope r x := by
      exact setIntegral_congr_fun measurableSet_Ioc
        (fun r hr => (angular_formula ⟨hr.1,hr.2.trans_lt hB.2⟩ ht).symm)
    _ = _ := by rw [integral_integral_swap hi]; simp_rw [turn_formula hB]

end ModularTime.Gowdy.HistoryReader.Grid
