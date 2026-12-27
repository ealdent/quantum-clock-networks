import Formal.ClockBinaryStatesEquality

/-!
For any number of independent transitions the natural price
involves a power of the square root of the mean error. This works
for odd visible rank and for lotteries with variable dimensions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

open Real

theorem flat (p : 0 < n) (f : Fin n → ℝ) (h : ∀ i, 0 ≤ f i) :
    (∏ j, Real.sqrt (f j)) ≤ (Real.sqrt (uniform f))^n := by
  have z : 0 ≤ uniform f := div_nonneg (sum_nonneg fun j _ => h j) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← prod_pow,pow_right_comm,Real.sq_sqrt z]
  exact (le_of_eq (prod_congr rfl fun i _ => Real.sq_sqrt (h i))).trans (arithmetic p h)

theorem price (D : Reader H Y) (s : SymmetricOp H) (b : Sharp P)
    (g : Storage.independent L) (p : 0 < n) :
    charge L ≤ (Fintype.card Y:ℝ) * (Real.sqrt (D.error L))^n :=
  (correction L (fun j => D.pair (L j)) (D.necessary L s b g)).trans
    (mul_le_mul_of_nonneg_left (flat p _ (fun j => (D.pair_iv (L j) b).1)) (by positivity))

theorem root_average {w r : I → ℝ} (h : ∀ i, 0 ≤ w i) (u : ∑ i, w i = 1)
    (a : ∀ i, 0 ≤ r i) :
    (∑ i, w i * Real.sqrt (r i)) ≤ Real.sqrt (∑ i, w i*r i) := by
  apply Real.le_sqrt_of_sq_le
  have e := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * Real.sqrt (r i))
  simpa only [← mul_assoc,mul_self_sqrt (h _),mul_pow,Real.sq_sqrt (h _),
    Real.sq_sqrt (a _),u,one_mul] using e

end ClockNetwork.BinaryStates
