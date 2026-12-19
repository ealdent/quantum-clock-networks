import Formal.ClockFlagBinary

/-!
The probability difference of any event equals its
difference on two orthogonal unit vectors, times one
scalar. A binary measurement can separate these vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

variable (η : ℝ) (i j : ZMod d)
variable {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (k : ZMod r)

theorem distinguish :
    distribution Q η i k - distribution Q η j k =
      factor η / 5 * (expect Q k (plusMode η i j) - expect Q k (minusMode η i j)) := by
  rw [distribution,distribution,plusMode,minusMode,difference]
  rw [← mul_assoc,div_mul_eq_mul_div,inverse_factor]
  ring

theorem prob_le (u : Window d → ℂ) (g : dot u u = 1) : expect Q k u ≤ 1 := by
  have e : ∑ l, expect Q l u = 1 := by
    simp only [expect,← Complex.re_sum,Q.total,g,Complex.one_re]
  exact le_trans (single_le_sum (f:=fun l => expect Q l u)
    (fun i _ => Q.nonneg i u) (mem_univ k)) e.le

variable (h : i ≠ j)
include h
theorem event_bound :
    distribution Q η i k - distribution Q η j k ≤ factor η / 5 := by
  rw [distinguish]
  exact mul_le_of_le_one_right (div_nonneg (factor_pos η).le (by norm_num))
    (le_trans (sub_le_self _ (Q.nonneg ..)) (prob_le Q k _ (plusMode_unit η i j h)))

def binary : Family (ZMod 2) (Window d) where
  vec l := if l=0 then plusMode η i j else minusMode η i j
  orth u v := by
    have g : dot (minusMode η i j) (plusMode η i j) = 0 := by
      rw [← dual,separate η i j h,map_zero]
    have cases2 (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
    rcases cases2 u with rfl|rfl <;> rcases cases2 v with rfl|rfl <;>
      simp [plusMode_unit η i j h,minusMode_unit η i j h,separate η i j h,g]

theorem reads_binary :
    distribution (binary η i j h).detector η i 0 -
      distribution (binary η i j h).detector η j 0 = factor η / 5 := by
  let P := binary η i j h
  have a : plusMode η i j = P.vec 0 := by simp [P,binary]
  have b : minusMode η i j = P.vec 1 := by simp [P,binary]
  rw [distinguish,a,b,expect,expect,P.reads_basis,P.reads_basis]
  simp

end ClockNetwork.Flag
