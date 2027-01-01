import TorusMovingCancel
import TorusMovingRhoBase

/-! # Strong metric transport estimates and a secant without derivative loss

In a difference with the metric displacement held fixed, the momentum is
only tested in L² and the shift is only tested through its first spatial jet.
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

theorem size (X : Tensor R) : 0 ≤ H1 X := add_nonneg (M_nonneg X) (G_nonneg X)

theorem entry (X : Tensor R) (i j : I) : L (X i j) ≤ H1 X :=
  (L_tensor X i j).trans (le_add_of_nonneg_right (G_nonneg _))

theorem d_entry (X : Tensor R) (i j k : I) : L (chart.d k (X i j)) ≤ H1 X :=
  (L_tensor (dT chart k X) i j).trans ((M_d X k).trans
    (le_add_of_nonneg_left (M_nonneg _)))

theorem mul_entry {p q : R} {x : ℝ}
    (hp : ∀ t, |eval t p| ≤ m) (hq : L q ≤ x) : L (p*q) ≤ m*x :=
  (L_mul hp q).trans (mul_le_mul_of_nonneg_left hq ((abs_nonneg _).trans (hp 0)))

theorem sum_bound {v : I → ℝ} {u : ℝ} (h : ∀ i, |v i| ≤ u) :
    |∑ i, v i| ≤ 3*u := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [I] using (sum_le_sum (s:=univ) fun i _ => h i)

theorem lie_norm (hy : ∀ x k, |eval x (Y k)| ≤ ε)
    (dy : ∀ x r k, |eval x (chart.d r (Y k))| ≤ ε) (X : Tensor R) :
    M (lie chart Y X) ≤ 81*ε*H1 X := by
  rw [show 81*ε*H1 X = 9*(3*(ε*H1 X + ε*H1 X + ε*H1 X)) by ring]
  refine gauge_M_entries fun i j => gauge_L_sum fun k => ?_
  refine (L_add _ _).trans (add_le_add ((L_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact mul_entry (fun x => hy x k) (d_entry X i j k)
  · rw [mul_comm]
    exact mul_entry (fun x => dy x i k) (entry X k j)
  rw [mul_comm]
  exact mul_entry (fun x => dy x j k) (entry X i k)

theorem strong (hy : ∀ x k, |eval x (Y k)| ≤ ε)
    (dy : ∀ x r k, |eval x (chart.d r (Y k))| ≤ ε) (X B : Tensor R) :
    |avg (pair B (lie chart Y X))| ≤ 81*ε*M B*H1 X := by
  refine (M_cs _ _).trans ((mul_le_mul_of_nonneg_left (lie_norm hy dy X)
    (M_nonneg B)).trans_eq ?_)
  ring

end Shift

theorem shift_secant (hy : ∀ x k, |eval x (Y' k)| ≤ m)
    (dy : ∀ x r k, |eval x (chart.d r (Y' k))| ≤ m)
    (hδ : ∀ x k, |eval x ((Y'-Y) k)| ≤ δ)
    (dδ : ∀ x r k, |eval x (chart.d r ((Y'-Y) k))| ≤ δ)
    (X B B' : Tensor R) :
    |avg (pair B' (lie chart Y' X)) - avg (pair B (lie chart Y X))| ≤
      81*(m*M (B'-B)+δ*M B)*H1 X := by
  have e : avg (pair B' (lie chart Y' X)) - avg (pair B (lie chart Y X)) =
      avg (pair (B'-B) (lie chart Y' X)) + avg (pair B (lie chart (Y'-Y) X)) := by
    rw [TorusLapse.lie_shift_sub,sub_pair,pair_sub,map_sub,map_sub]
    ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add (Shift.strong hy dy X (B'-B))
    (Shift.strong hδ dδ X B)).trans_eq (by ring))

#print axioms Shift.lie_norm
#print axioms shift_secant

end ADM.Quantum.Motion.Moving
