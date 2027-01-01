import TorusMovingShiftSymbol

/-! # Use the scalar constraint in the transported direction

A first-jet multiplier against the momentum correction is inexpensive
when multiplied by another component of the correcting gradient.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
variable {X B B' U A : Tensor R} {Y Y' : Vec R} {f y : R} {K : ℝ}
open Corrector (Bound)

namespace Shift

theorem source_D (hj : ∀ i j, Bound True ((g z).b i j) K)
    (ha : ∀ i j, Bound True (A i j) K) (hy : Bound True y ε) (f : R) (r : I) :
    |avg (y * chart.d r f * pair A (gaugePart z f))| ≤
      1296*K^3*ε*W (grad chart f)^2 := by
  rw [pair_comm A,← pair_mul,average,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show 1296*K^3*ε*W (grad chart f)^2 =
      1/2*(3*(3*(3*(3*(2*(2*(4*K^2)*(2*ε*K))*W (grad chart f)^2))))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine sum_bound fun i => sum_bound fun j => sum_bound fun k => sum_bound fun l => ?_
  have hp := (P_jet hj i j k l).mul (hy.mul (ha i j))
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    show P (g z).b i j k l * hess f k l * (y * chart.d r f * A i j) =
      P (g z).b i j k l * (y * A i j) * hess f k l * chart.d r f by ring]
  exact triple_test (hp.2 trivial) f k l r

theorem source (hj : ∀ i j, Bound True ((g z).b i j) K)
    (ha : ∀ i j, Bound True (A i j) K) (hy : Bound True y ε)
    (hB : U + gaugePart z f = B)
    (hr : L (LinearRic (g z).b X - pair A B) ≤ K*(W (grad chart f) + M U + H1 X))
    (r : I) :
    |avg (y * chart.d r f * LinearRic (g z).b X)| ≤
      ε*W (grad chart f)*(K*(W (grad chart f) + M U + H1 X))
      + ε*W (grad chart f)*(9*K*M U) + 1296*K^3*ε*W (grad chart f)^2 := by
  have hdf := mul_entry hy.1 (L_d f r)
  have he := (L_nonneg _).trans hdf
  have hu := gauge_pair_cap (A:=A) (m:=K) (fun x i j => (ha i j).1 x) U
  have eq : y * chart.d r f * LinearRic (g z).b X =
      y * chart.d r f * (LinearRic (g z).b X - pair A B) +
      y * chart.d r f * pair A U + y * chart.d r f * pair A (gaugePart z f) := by
    rw [← hB,pair_add]
    ring
  rw [eq,map_add,map_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) (source_D hj ha hy f r))
  · exact (L_cs _ _).trans (mul_le_mul hdf hr (L_nonneg _) he)
  exact (L_cs _ _).trans (mul_le_mul hdf hu (L_nonneg _) he)

#print axioms source_D
#print axioms source

end Shift

end ADM.Quantum.Motion.Moving
