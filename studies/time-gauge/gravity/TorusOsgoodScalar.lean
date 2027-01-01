import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Tangent inequalities and the exact logarithmic comparison curve -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 520000

/-- Osgood modulus with continuous value zero at the origin. -/
def phi (D x : ℝ) := x * log (D/x)

/-- The time-T solution of x' = C x log(D/x) for initial value A. -/
def bound (D C T A : ℝ) := D * (A/D) ^ exp (-(C*T))

def level (D C A t : ℝ) := log (D/A) * exp (-(C*t))

theorem phi_zero (D : ℝ) : phi D 0 = 0 := by simp [phi]

/-- A supporting line with intercept equal to the contact point. -/
theorem tangent (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 < y) :
    phi D x ≤ (log (D/y)-1)*x+y := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [phi_zero,mul_zero,zero_add]
    exact hy.le
  have e := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne',sub_mul (y/x),div_mul_cancel₀ _ hx.ne',one_mul] at e
  rw [phi,Real.log_div hD.ne' hx.ne',Real.log_div hD.ne' hy.ne']
  linarith

theorem bound_zero (D C T : ℝ) : bound D C T 0 = 0 := by
  rw [bound,zero_div,Real.zero_rpow (Real.exp_pos _).ne',mul_zero]

theorem bound_mono (hD : 0 < D) (C T : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    bound D C T x ≤ bound D C T y :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hx hD.le)
    (div_le_div_of_nonneg_right hxy hD.le) (Real.exp_pos _).le) hD.le

theorem bound_continuous (D C T : ℝ) : Continuous (bound D C T) := by
  exact continuous_const.mul ((continuous_id.div_const _).rpow_const
    (fun _ => Or.inr (Real.exp_pos _).le))

theorem bound_near_zero (D C T : ℝ) : Tendsto (bound D C T) (𝓝 0) (𝓝 0) :=
  by simpa only [bound_zero] using (bound_continuous D C T).continuousAt (x:=0) |>.tendsto

theorem bound_eq (hD : 0 < D) (ha : 0 < A) (C t : ℝ) :
    bound D C t A = D * exp (-level D C A t) := by
  rw [bound,Real.rpow_def_of_pos (div_pos ha hD),level,Real.log_div ha.ne' hD.ne',
    Real.log_div hD.ne' ha.ne',← neg_mul (log D-log A),neg_sub]

theorem bound_pos (hD : 0 < D) (ha : 0 < A) (C t : ℝ) :
    0 < bound D C t A := by rw [bound_eq hD ha]; positivity

theorem log_bound (hD : 0 < D) (ha : 0 < A) (C t : ℝ) :
    log (D / bound D C t A) = level D C A t := by
  rw [bound_eq hD ha,Real.log_div hD.ne' (mul_pos hD (Real.exp_pos _)).ne',
    Real.log_mul hD.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem bound_start (hD : 0 < D) (C A : ℝ) : bound D C 0 A = A := by
  rw [bound,mul_zero,neg_zero,Real.exp_zero,Real.rpow_one,mul_div_cancel₀ _ hD.ne']

theorem level_one (hD : 0 < D) (ha : 0 < A) (hc : 0 ≤ C)
    (hb : bound D C T A ≤ D / exp 1) {t : ℝ} (ht : t ≤ T) : 1 ≤ level D C A t := by
  rw [bound_eq hD ha,div_eq_mul_inv,← Real.exp_neg] at hb
  have hT := Real.exp_le_exp.mp (le_of_mul_le_mul_left hb hD)
  have e : 1 ≤ level D C A T := neg_le_neg_iff.mp hT
  have h : 0 ≤ log (D/A) := nonneg_of_mul_nonneg_left (zero_le_one.trans e) (Real.exp_pos _)
  exact e.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht hc))) h)

theorem level_deriv (D C A t : ℝ) :
    HasDerivAt (level D C A) (-C*level D C A t) t := by
  have h := ((((hasDerivAt_id' t).const_mul C).neg).exp).const_mul (log (D/A))
  convert h using 1
  simp only [level,Pi.neg_apply]
  ring

#print axioms tangent
#print axioms bound_continuous
#print axioms level_one
#print axioms level_deriv
end ADM.Quantum.Osgood
