import Formal.ClockDualToneLower

/-!
For a known error target, the necessary depth is bounded
below by a logarithm over the square of the mismatch. The
four-setting count has the same dependence up to constants.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}
variable {a b A B c D : ℝ} {z : ℝ}

theorem radius_small (b : 0 < p) (d : 0 < q) (β : ℝ) : radius p q β ≤ 1 := by
  rw [radius,div_le_iff₀ (by positivity),one_mul]
  have a : (1:ℝ) ≤ p := by exact_mod_cast b
  have z : (1:ℝ) ≤ q := by exact_mod_cast d
  linarith [(angle_range (q*β)).2,pi_lt_four]

theorem necessary (a : Minimum r β δ) (g : δ ≤ 1)
    (d : ε ≤ 1/2) (e : Achieves r β ε n) :
    exp (-2*n*δ^2) ≤ 4*ε*(1-ε) := by
  apply le_trans _ (adaptive a d e)
  have h := exponential δ a.range.1 g
  have m := pow_le_pow_left₀ (exp_pos _).le h n
  rw [← exp_nat_mul] at m
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le m 2)
  rw [sq (exp _),← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem log_bound (a : Minimum r β δ) (g : δ ≤ 1)
    (d : ε ≤ 1/2) (e : Achieves r β ε n) :
    0 < ε ∧ log (1/(4*ε*(1-ε))) ≤ 2*n*δ^2 := by
  have l := necessary a g d e
  have y : 0 < 4*ε*(1-ε) := (exp_pos _).trans_le l
  refine ⟨by nlinarith,?_⟩
  rw [log_div one_ne_zero y.ne',log_one,zero_sub]
  linarith [(le_log_iff_exp_le y).mpr l]

theorem scaled (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ) (k : 0 < n)
    (y : 8*exp (-(n:ℝ)*δ^2/18) ≤ ε) : Achieves r β ε (4*n) := by
  obtain ⟨F,b,l⟩ := (upper a d m k).achieves
  refine ⟨F,b,fun t f => (sub_le_sub_left (le_trans ?_ y) 1).trans (l t f)⟩
  have u : δ/2 ≤ sin δ := by
    apply le_trans _ (mul_le_sin a.range.1 a.range.2)
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]) m.le
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ δ/2) u 2)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

end ClockNetwork.DualTone
