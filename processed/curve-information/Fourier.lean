import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Counterexample to the discrete-entropy estimate (20) in arXiv:2403.17345v2.
   The separate mutual-information estimate (16) survives. -/
noncomputable section
open Real
namespace FourierTest

def q : ℝ := exp (-20)

theorem weights : 0 < q ∧ 2*q < 1-q := by
  have a : 21 ≤ exp 20 := by linarith [add_one_le_exp 20]
  unfold q
  rw [exp_neg]
  have h : (exp 20)⁻¹ ≤ (21 : ℝ)⁻¹ := one_div_le_one_div_of_le (by norm_num) a
    |>.trans_eq (one_div _)
    |> (fun x => by simpa only [one_div] using x)
  exact ⟨by positivity, by linarith⟩

theorem normalization : q/2 + (1-q) + q/2 = 1 := by ring

theorem variance :
    q/2 * (-1)^2 + (1-q) * 0^2 + q/2 * 1^2 = q := by ring

theorem coefficient : π * exp 1 < 16 := by
  have lo := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at lo
  have t : 1 ≤ log (2^2) := by rw [log_pow]; norm_num; linarith
  have e : exp 1 ≤ 4 := by
    have u := exp_le_exp.mpr t
    rw [exp_log (by norm_num)] at u
    linarith
  nlinarith [mul_lt_mul_of_pos_right pi_lt_four (exp_pos 1)]

theorem counterexample :
    log (1+2*π*exp 1*q)/2 <
      -(q/2)*log (q/2) - (1-q)*log (1-q) - (q/2)*log (q/2) := by
  obtain ⟨h,h'⟩ := weights
  have e : log q = -20 := log_exp _
  have u := log_le_log (by positivity : 0 < q/2) (by linarith : q/2 ≤ q)
  have a := mul_le_mul_of_nonneg_left (u.trans e.le) h.le
  have b := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-q by linarith)
    (log_nonpos (show 0 ≤ 1-q by linarith) (by linarith))
  have c := log_le_sub_one_of_pos (by positivity : 0 < 1+2*π*exp 1*q)
  linarith [mul_lt_mul_of_pos_right coefficient h]

#print axioms weights
#print axioms normalization
#print axioms variance
#print axioms coefficient
#print axioms counterexample
end FourierTest
