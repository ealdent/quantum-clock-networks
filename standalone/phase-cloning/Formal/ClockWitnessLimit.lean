import Formal.ClockWitnessTangent

/-!
A supporting line bounds three-way agreement on every
stationary input. The coefficient of the pair's failure
probability can be varied without changing the test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

theorem priced_mass (w : Tags d Y) (a : ℝ) :
    weightedMass (price a) (change w) =
      (1+a) * weightedMass (fun q => (capacity q)⁻¹) (change w) - a * mass w := by
  rw [← fourier_mass w,weightedMass,weightedMass,mass,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [price,excess]; ring

variable (F : Operator (X × X)) (H : Operator Y) (A B : Family (ZMod d) X)
variable (u : (X × X) × Y → ℂ) {E δ r : ℝ} (f : Ladder F A B E δ)
variable (s : SymmetricOp F) (k : SymmetricOp H) (p : δ ≠ 0) (e : Eigen (joined F H) r u)
include f s k p e

theorem three_bound (Q : Meter d Y) {a : ℝ} (h : 0 ≤ a) :
    three A B Q u ≤ factor d a * (weight u + a * (weight u - success A B u)) := by
  have j := score_bound Q (tags A B u) (price a) (price_pos h)
  rw [priced_mass] at j
  have t := mul_le_mul_of_nonneg_left (constrained F H A B u f s k p e)
    (by positivity : 0 ≤ 1+a)
  have c := j.trans (mul_le_mul_of_nonneg_left (sub_le_sub t (le_refl (a*mass (tags A B u))))
    (factor_pos h).le)
  refine (three_le A B Q u).trans ((add_le_add c
    (fallback_cost h (d:=d) (pop_le A B u))).trans_eq ?_)
  rw [success_eq]
  unfold factor
  ring

end ClockNetwork.Witness
