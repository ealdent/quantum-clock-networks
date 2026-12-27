import Formal.ClockReservoirVariance

/-!
Minimize the spread of this construction over a common
energy origin. Only deviations from the arithmetic mean
of the full list of energy levels matter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n]

variable (E : I → ℝ) (c : ℝ)
def midpoint := (∑ i, E i)/(Fintype.card I:ℝ)

omit [DecidableEq I] in
theorem cost_nn : 0 ≤ sizeSq E c := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem centered_labels : ∑ i, (E i - midpoint E) = 0 := by
  by_cases g : Nonempty I
  · have a : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,midpoint,
      mul_div_cancel₀ _ a.ne',sub_self]
  have := not_nonempty_iff.mp g
  exact sum_of_isEmpty _

omit [DecidableEq I] in
theorem shift_origin :
    sizeSq E c = sizeSq E (midpoint E) + Fintype.card I * (midpoint E-c)^2 := by
  have a (i : I) : (E i-c)^2 = (E i-midpoint E)^2 + (midpoint E-c)^2 +
      2*(midpoint E-c)*(E i-midpoint E) := by ring
  unfold sizeSq
  simp only [a,sum_add_distrib,← mul_sum,centered_labels,mul_zero,add_zero,sum_const,
    nsmul_eq_mul,card_univ]

theorem cheapest : (bank n E (midpoint E)).variance ≤ (bank n E c).variance := by
  have a := (range_match n).1
  have b : 0 ≤ spread n := by unfold spread;positivity
  rw [variance,variance,shift_origin E c]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) b

end ClockNetwork.Reservoir
