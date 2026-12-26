import Formal.ClockWitnessWeightsGrid

/-!
A stationary additive state obeys a budget for its
equal-time components. The bound is uniform over all
finite memories, all their spectra and all degeneracies.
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

omit [NeZero d] in
theorem exclusive (q i j : ZMod d) (n : shift i (i-q) ≠ shift j (j-q)) :
    dot (entries A B u q i) (entries A B u q j) = 0 := by
  refine separate H k _ _ (complement F H (grid A B) u (i,i-q) s e (f _))
    (complement F H (grid A B) u (j,j-q) s e (f _)) ?_
  intro eq
  exact n (mul_right_cancel₀ p (add_left_cancel (sub_right_inj.mp eq)))

theorem component_le (q : ZMod d) :
    componentMass A B u q ≤ capacity q * sectionMass A B u q := by
  have h := coherent (entries A B u q) q (exclusive F H A B u f s k p e q)
  have a (v : Y → ℂ) : weight (amp d • v) = (1/(d:ℝ)) * weight v := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum,amp_unit]
  rw [componentMass,readback,a,capacity,sectionMass]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(d:ℝ))).trans_eq (by ring)

theorem constrained :
    weightedMass (fun q => (capacity q)⁻¹) (change (tags A B u)) ≤ population A B u := by
  rw [sum_mass]
  exact sum_le_sum fun q _ => (inv_mul_le_iff₀ (cap_pos q)).mpr
    (component_le F H A B u f s k p e q)

end ClockNetwork.Witness
