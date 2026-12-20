import Formal.ClockLampTrialsReadout

/-!
The first integer certified by this particular uniform
bound at 0.045 and 99 percent. This need not be the
least number of samples needed for a real decision.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

open Real

theorem enough : 2800 ≤ exp (3920*(45/1000)^2) := by
  have j : 26972/10000 ≤ exp (3969/4000) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  rw [show (3920:ℝ)*(45/1000)^2 = (8:ℕ)*(3969/4000:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) j 8)

theorem previous : exp (3919*(45/1000)^2) < 2800 := by
  have j : exp (317439/320000) ≤ 26968/10000 := by
    apply le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) _
    norm_num [sum_range_succ,Nat.factorial]
  rw [show (3919:ℝ)*(45/1000)^2 = (8:ℕ)*(317439/320000:ℝ) by norm_num,exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le j 8) (by norm_num)

theorem criterion {n : ℕ} {r : ℝ} (e : 0 < r) :
    loss n ε ≤ r ↔ 28/r ≤ exp (n*ε^2) := by
  rw [loss,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),div_le_iff₀ e,mul_comm r]

theorem threshold (n : ℕ) : loss n (45/1000) ≤ 1/100 ↔ 3920 ≤ n := by
  rw [criterion (by norm_num),show (28:ℝ)/(1/100) = 2800 by norm_num]
  constructor
  · intro e
    by_contra! b
    have g : (n:ℝ) ≤ 3919 := by exact_mod_cast (show n ≤ 3919 by omega)
    exact (not_le.mpr previous) (e.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right g (sq_nonneg _))))
  intro e
  exact enough.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast e) (sq_nonneg _)))

end ClockNetwork.LampTrials
