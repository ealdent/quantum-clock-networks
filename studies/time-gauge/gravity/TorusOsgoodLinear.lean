import TorusOsgoodScalar

/-! # The time-dependent tangent equation and its integrating factor -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 570000
variable {t : ℝ} {U G : ℝ → ℝ}

theorem bound_deriv (hD : 0 < D) (ha : 0 < A) (C t : ℝ) :
    HasDerivAt (fun s => bound D C s A) (C*level D C A t*bound D C t A) t := by
  simp only [bound_eq hD ha]
  convert ((level_deriv D C A t).neg.exp.const_mul D) using 1
  simp only [Pi.neg_apply]
  ring

def slope (D C A t : ℝ) := C * (level D C A t - 1)

def factor (D C A t : ℝ) := exp (C*t + level D C A t)

theorem factor_pos (D C A t : ℝ) : 0 < factor D C A t := Real.exp_pos _

theorem factor_deriv (D C A t : ℝ) :
    HasDerivAt (factor D C A) (-slope D C A t * factor D C A t) t := by
  convert (((hasDerivAt_id' t).const_mul C).add (level_deriv D C A t)).exp using 1
  simp only [factor,slope,Pi.add_apply]
  ring

theorem slope_nonneg (hD : 0 < D) (ha : 0 < A) (hc : 0 ≤ C)
    (hb : bound D C T A ≤ D / exp 1) (ht : t ≤ T) : 0 ≤ slope D C A t :=
  mul_nonneg hc (sub_nonneg.mpr (level_one hD ha hc hb ht))

theorem support (hD : 0 < D) (ha : 0 < A) (hc : 0 ≤ C) (hx : 0 ≤ x) (t : ℝ) :
    C*phi D x ≤ slope D C A t*x + C*bound D C t A := by
  have e := mul_le_mul_of_nonneg_left (tangent hD hx (bound_pos hD ha C t)) hc
  rwa [log_bound hD ha,mul_add,← mul_assoc] at e

theorem linear_bound (hD : 0 < D) (ha : 0 < A) (ht : 0 ≤ T)
    (hu : ContinuousOn U (Icc 0 T)) (h₀ : U 0 ≤ A)
    (hg : ∀ s ∈ Ioo 0 T, HasDerivAt U (G s) s)
    (hb : ∀ s ∈ Ioo 0 T, G s ≤ slope D C A s * U s + C*bound D C s A) :
    U T ≤ bound D C T A := by
  let W := fun s => factor D C A s * (U s - bound D C s A)
  have hw : ContinuousOn W (Icc 0 T) :=
    (show Continuous (factor D C A) from continuous_iff_continuousAt.mpr
      fun s => (factor_deriv D C A s).continuousAt).continuousOn.mul
       (hu.sub (show Continuous (fun s => bound D C s A) from
         continuous_iff_continuousAt.mpr fun s => (bound_deriv hD ha C s).continuousAt).continuousOn)
  have hd (s) (hs : s ∈ Ioo 0 T) : HasDerivAt W (factor D C A s *
      (G s - (slope D C A s * U s + C*bound D C s A))) s := by
    convert (factor_deriv D C A s).mul ((hg s hs).sub (bound_deriv hD ha C s)) using 1
    simp only [slope,Pi.sub_apply]
    ring
  have hm : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hw ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (factor_pos _ _ _ _).le (sub_nonpos.mpr (hb s hs))
  have e := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h : W 0 ≤ 0 := by
    unfold W
    rw [bound_start hD]
    exact mul_nonpos_of_nonneg_of_nonpos (factor_pos _ _ _ _).le (sub_nonpos.mpr h₀)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (e.trans h) (factor_pos _ _ _ _))

#print axioms bound_deriv
#print axioms support
#print axioms linear_bound
end ADM.Quantum.Osgood
