import Formal.ClockWitnessConstraint

/-!
In a stationary state a mismatch probability of ε costs
at most dε in fidelity with the original clock state.
This remains true with arbitrary leakage outside the grid.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (F : Operator (X × X)) (H : Operator Y) (A B : Family (ZMod d) X)
variable (u : (X × X) × Y → ℂ) {E δ r : ℝ} (f : Ladder F A B E δ)
variable (s : SymmetricOp F) (k : SymmetricOp H) (p : δ ≠ 0) (e : Eigen (joined F H) r u)
include f s k p e

theorem concentration (q : ZMod d) :
    d * componentMass A B u q ≤
      ((d:ℝ)-1) * sectionMass A B u q + if q=0 then componentMass A B u 0 else 0 := by
  have a := component_le F H A B u f s k p e q
  have h : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have v : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  rw [capacity,div_mul_eq_mul_div,le_div_iff₀ h,mul_comm] at a
  by_cases z : q=0
  · subst q
    rw [if_pos rfl,count_zero] at *
    have l := le_of_mul_le_mul_left a h
    nlinarith
  rw [if_neg z,add_zero]
  have t : (count q:ℝ) ≤ (d:ℝ)-1 := by
    rw [← Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne d))]
    exact_mod_cast count_lt z
  exact a.trans (mul_le_mul_of_nonneg_right t (sum_nonneg fun _ _ => weight_nn _))

theorem robust (d2 : 2 ≤ d) :
    weight u - d * (weight u - success A B u) ≤ componentMass A B u 0 := by
  have a := sum_le_sum (s:=univ) fun q _ => concentration F H A B u f s k p e q
  simp only [sum_add_distrib,← mul_sum,sum_components,← sum_mass,
    sum_ite_eq',mem_univ,if_true] at a
  have h : (2:ℝ) ≤ d := by exact_mod_cast d2
  rw [success_eq,mul_sub,mul_add,mul_div_cancel₀ _ (by linarith : (d:ℝ) ≠ 0)]
  nlinarith [pop_le A B u]

end ClockNetwork.Witness
