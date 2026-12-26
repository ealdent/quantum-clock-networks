import Formal.ClockWitnessThree

/-!
Weight each Fourier residue by the inverse of its largest
coherent fraction, then charge extra for disagreements.
The reciprocal mean gives supporting lines to the optimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

def excess (q : ZMod d) := (capacity q)⁻¹ - 1
def price (a : ℝ) (q : ZMod d) := (capacity q)⁻¹ + a * excess q
def factor (d : ℕ) [NeZero d] (a : ℝ) := inverseMean (d:=d) (price a)

theorem full_capacity : capacity (0:ZMod d) = 1 := by
  rw [capacity,count_zero,div_self (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)]

theorem excess_nn (q : ZMod d) : 0 ≤ excess q := by
  rw [excess,sub_nonneg,one_le_inv₀ (cap_pos q)];exact cap_le q

theorem excess_pos {q : ZMod d} (h : q ≠ 0) : 0 < excess q := by
  have g : 0 < d := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [excess,sub_pos,one_lt_inv₀ (cap_pos q),capacity,div_lt_one (by positivity)]
  exact_mod_cast Nat.lt_of_le_pred g (count_lt h)

theorem price_zero (a : ℝ) : price a (0:ZMod d) = 1 := by simp [price,excess,full_capacity]

variable {a : ℝ} (p : 0 ≤ a)
include p

theorem price_pos (q : ZMod d) : 0 < price a q :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr (cap_pos q)) (mul_nonneg p (excess_nn q))

theorem factor_lower : 1/(d:ℝ) ≤ factor d a := by
  have g := single_le_sum (f:=fun q : ZMod d => (price a q)⁻¹)
    (fun q _ => (inv_pos.mpr (price_pos p q)).le) (mem_univ 0)
  simp only [price_zero,inv_one] at g
  exact div_le_div_of_nonneg_right g (Nat.cast_nonneg _)

theorem factor_pos : 0 < factor d a :=
  lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)))
    (factor_lower p)

theorem fallback_cost {w n : ℝ} (h : n ≤ w) :
    (w-n)/d ≤ factor d a * ((w-n) + a * ((w-n)-(w-n)/d)) := by
  have b : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have k := sub_nonneg.mpr h
  have v := div_le_self k b
  conv_lhs => rw [← mul_one_div (w-n),mul_comm (w-n)]
  refine (mul_le_mul_of_nonneg_right (factor_lower p) k).trans ?_
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg p (sub_nonneg.mpr v))) (factor_pos p).le

end ClockNetwork.Witness
