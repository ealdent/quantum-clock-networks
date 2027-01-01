import LapseFirstSpin

/-! # Factorization of the symmetric average with both adjacent modes retained -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable (t : Turn) (x y : Point)

theorem edge_step (n : ℕ) :
    edge t x y n + edge t x y (n+1) = 2 * edge t x y 0 * dot t x y (n+1) := by
  unfold edge dot uC uS
  rw [show co t 1 = t.x by change t.x*1 - t.y*0 = _; ring,
    show si t 1 = t.y by change t.y*1 + t.x*0 = _; ring,
    show co t 0 = 1 from rfl, show si t 0 = 0 from rfl,
    co_step t (n+1),si_step t (n+1),← co_back t n,← si_back t n]
  simp only [map_add,map_sub,map_mul,map_one,map_zero]
  ring

theorem edge_kernel (N : ℕ) :
    pairSum (edge t x y) N = edge t x y 0 * square (dot t x y) (det t x y) N := by
  apply pair_square _ _ (spin_corr t x y) (spin_norm t x y) (edge_step t x y)
  · change eval x 1 * eval y 1 + eval x 0 * eval y 0 = 1
    simp
  · change eval x 1 * eval y 0 - eval x 0 * eval y 1 = 0
    simp

theorem edge_abs (n : ℕ) : |edge t x y n| ≤ 8 := by
  have hc (z) : |uC t z n + uC t z (n+1)| ≤ 2 := by
    exact (abs_add_le _ _).trans ((add_le_add (co_bound _ _ _) (co_bound _ _ _)).trans (by norm_num))
  have hs (z) : |uS t z n + uS t z (n+1)| ≤ 2 := by
    exact (abs_add_le _ _).trans ((add_le_add (si_bound _ _ _) (si_bound _ _ _)).trans (by norm_num))
  rw [edge]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hc x) (hc y) (abs_nonneg _) (by norm_num))
    (mul_le_mul (hs x) (hs y) (abs_nonneg _) (by norm_num))).trans (by norm_num)

#print axioms edge_step
#print axioms edge_kernel
#print axioms edge_abs

end ADM.LapseShell.First
