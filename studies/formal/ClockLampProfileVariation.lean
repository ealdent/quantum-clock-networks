import Formal.ClockLampCutClock

/-!
A finite sequence of signed lamp differences sums to zero.
Half its absolute sum is both the positive and negative mass.
Grouping labels can only decrease that quantity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]

def amount (x : I → ℝ) := (∑ i, |x i|)/2

def rise (x : I → ℝ) (i : I) := max (x i) 0

theorem nonnegative (x : I → ℝ) : 0 ≤ amount x :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem rises {x : I → ℝ} (b : ∑ i, x i = 0) : ∑ i, rise x i = amount x := by
  have j (i : I) : rise x i = (|x i|+x i)/2 := by
    unfold rise
    rcases le_total 0 (x i) with h|h
    · rw [max_eq_left h,abs_of_nonneg h];ring
    rw [max_eq_right h,abs_of_nonpos h]
    ring
  simp only [j,← sum_div,sum_add_distrib,b,add_zero,amount]

theorem falls {x : I → ℝ} (b : ∑ i, x i = 0) : ∑ i, rise (-x) i = amount x := by
  have t : ∑ i, (-x) i = 0 := by simp [sum_neg_distrib,b]
  rw [rises t]
  simp only [amount,Pi.neg_apply,abs_neg]

def collect [DecidableEq J] (g : I → J) (x : I → ℝ) (j : J) :=
  ∑ i ∈ univ with g i = j, x i

variable [DecidableEq J]
theorem preserves (g : I → J) (x : I → ℝ) : ∑ j, collect g x j = ∑ i, x i :=
  sum_fiberwise univ g x

theorem decreases (g : I → J) (x : I → ℝ) : amount (collect g x) ≤ amount x := by
  have l (j : J) : |collect g x j| ≤ collect g (fun i => |x i|) j :=
    abs_sum_le_sum_abs _ _
  exact div_le_div_of_nonneg_right ((sum_le_sum fun j _ => l j).trans_eq (preserves _ _))
    (by norm_num)

end ClockNetwork.LampProfile
