import Formal.ClockOffsetPin

/-!
Inside the common kernel the entire energy of a private
source is exactly two fifths of its input penalty. A zero
is equivalent to fixing that factor for every opposite label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (i : Bool) (M : Operator (ZMod d)) (z : Policy d)

theorem port_cost (l : Flags) (y : ZMod d) (h : ready i l) :
    ∑ k, weight (M (port (encode A B z) i l y k)) =
      if valid l then weight (M (line z i y))/5 else 0 := by
  have h' (k : Device d X) := private_wire A B i l y z k h
  have g (c : ℂ) (u : Source d) : weight (c • u) = Complex.normSq c * weight u := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
  simp only [h',map_smul,g,map_mul,amp_unit,← sum_mul,← mul_sum]
  rw [show ∑ k, Complex.normSq (answer A B (arrange i 0 y) l k) = _ from
    answer_mass A B _ l]
  split <;> push_cast <;> ring

theorem source_cost : localCost i M (encode A B z) = 2/5 * ∑ y, weight (M (line z i y)) := by
  have a (l : Flags) :
      (if ready i l then
          ∑ y, ∑ k, weight (M (port (encode A B z) i l y k)) else 0) =
      if ready i l then
        (if valid l then (∑ y, weight (M (line z i y)))/5 else 0) else 0 := by
    split
    next h =>
      simp only [port_cost A B i M z l _ h]
      by_cases t : valid l <;> simp [t,← sum_div]
    rfl
  rw [localCost]
  simp only [a,ready_weight]
  ring

theorem forced (φ : Source d) (h : weight φ = 1) :
    localCost i (pin φ) (encode A B z) = 0 ↔ ∀ y, ∃ c : ℂ, line z i y = c • φ := by
  rw [source_cost,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ)/5 ≠ 0),
    sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nn _)]
  simp only [mem_univ,forall_true_left,Selection.weight_zero,pin_kernel _ _ h]

end ClockNetwork.Offset
