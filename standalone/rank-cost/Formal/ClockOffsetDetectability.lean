import Formal.ClockOffsetBias

/-!
Compute the total variation between two forced laws.
The absent record has equal probability in both cases
and contributes zero to this distance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

def variation (p q : ZMod d → ℝ) := (∑ m, |p m-q m|)/2

variable (x z : ZMod d)
theorem displaced (g : x ≠ z) (c a : ℝ) (h : 0 ≤ a) :
    variation (fun m => (c + if x=m then a else 0)/5)
      (fun m => (c + if z=m then a else 0)/5) = a/5 := by
  have f (m : ZMod d) : |(c + if x=m then a else 0)/5 - (c + if z=m then a else 0)/5| =
      (if x=m then a/5 else 0) + (if z=m then a/5 else 0) := by
    by_cases e : x=m
    · subst m
      simp only [if_true,if_neg (Ne.symm g),add_zero,add_div,add_sub_cancel_left,
        abs_of_nonneg (by positivity : 0 ≤ a/5)]
    simp only [if_neg e,add_zero,zero_add]
    split
    · rw [abs_sub_comm,add_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    simp
  rw [variation]
  simp only [f,sum_add_distrib]
  simp

variable (A B : Family (ZMod d) X) (y : ZMod d) {b : ℝ}
theorem hidden_distance (g : x ≠ z) (h : 0 ≤ b) (k : b ≤ 1) :
    variation (receipt (prepare A B (Meter.ket x) (biased y b)))
      (receipt (prepare A B (Meter.ket z) (biased y b))) = b/5 := by
  unfold variation
  simp only [bias_law y h k]
  exact displaced (x-y) (z-y) (fun e => g (sub_left_inj.mp e)) _ _ h

theorem public_distance (ψ : Source d) (g : x ≠ z) (h : weight ψ = 1) :
    variation (decoded (prepare A B (Meter.ket x) ψ))
      (decoded (prepare A B (Meter.ket z) ψ)) = 1/5 := by
  unfold variation
  simp only [visible A B ψ h]
  simpa [variation,ite_div] using displaced x z g 0 1 zero_le_one

end ClockNetwork.Offset
