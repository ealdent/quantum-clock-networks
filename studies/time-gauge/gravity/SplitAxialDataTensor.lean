import SplitAxialDataBase

/-! The exact contraction at the identity metric. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

section Algebra
variable {S : Type} [CommRing S] [Algebra ℝ S]

theorem tensor_kinetic (p v a b t : S) :
    kineticNum delta (t • tensor p v a b) =
      t ^ 2 * (half S * p ^ 2 - p * v + 2 * (a ^ 2 + b ^ 2)) := by
  have hd : det (delta : Tensor S) = 1 := by simp +decide [det, delta]
  rw [kineticNum, hd, delta_both, pair_delta]
  simp [diag, pair, tensor, Fin.sum_univ_three]
  linear_combination -t ^ 2 * (p ^ 2 + (1 + 2 * half S) * p * v +
    2 * half S ^ 2 * v ^ 2) * (two_half (R := S))

theorem potential_flat (C : ADM.Chart S) : potentialNum C delta = 0 := by
  have hd (a i j : I) : C.d a (delta i j) = 0 := by
    by_cases h : i = j <;> simp [delta, h]
  have hf (l i j : I) : firstKind C delta l i j = 0 := by simp [firstKind, hd]
  have hg (k i j : I) : gamma C delta k i j = 0 := by simp [gamma, levi, hf]
  have hgd (a k i j : I) : gammaD C delta a k i j = 0 := by simp [gammaD, hf, hd]
  simp [potentialNum, ricciNum, pair, hgd, hg]

theorem tensor_density (C : ADM.Chart S) (p v a b t : S) :
    density C delta (t • tensor p v a b) =
      t ^ 2 * (half S * p ^ 2 - p * v + 2 * (a ^ 2 + b ^ 2)) := by
  rw [density, potential_flat, add_zero, tensor_kinetic]

end Algebra

theorem solve_iff {p : ℝ} (hp : p ≠ 0) (v a b : ℝ) :
    p ^ 2 / 2 - p * v + 2 * (a ^ 2 + b ^ 2) = 0 ↔ v = solve p a b := by
  rw [solve, ← sub_eq_iff_eq_add', eq_div_iff hp]
  constructor <;> intro h <;> linarith

theorem scaled_iff {p : ℝ} (hp : p ≠ 0) (v a b t : ℝ) :
    t ^ 2 * (p ^ 2 / 2 - p * v + 2 * (a ^ 2 + b ^ 2)) = 0 ↔
      t = 0 ∨ v = solve p a b := by
  rw [mul_eq_zero, sq_eq_zero_iff, solve_iff hp]

#print axioms tensor_kinetic
#print axioms potential_flat
#print axioms tensor_density
#print axioms solve_iff
#print axioms scaled_iff

end ADM.Split.AxialData
