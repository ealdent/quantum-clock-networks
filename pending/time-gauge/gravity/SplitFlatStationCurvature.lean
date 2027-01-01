import SplitFlatStationBase

/-! # Linearized scalar curvature for a common second-derivative stencil -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair Dispersion
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


/-- The trace Laplacian minus the double divergence of the metric variation. -/
def curvatureLinear (L : Second) (v : Raw n) (s : Cell n) : ℝ :=
  ∑ i, ∑ k, (read v s (L i i k k) - read v s (L i k i k))

namespace SecondStencil

variable {L : Second} (h : SecondStencil n L) (v : Raw n) (s : Cell n)

private theorem metric (i j : I) : read (diagStep n) s (q i j) = delta i j := by
  simp only [q, symField, id_eq, read_mul, read_half, read_add, read_letter, diagStep,
    Bool.false_eq_true, ↓reduceIte, delta_sym j i]
  ring

private theorem determinant : read (diagStep n) s deltaE = 1 := by
  simp +decide [deltaE, read_mul, read_minus, read_add, metric, delta]

private theorem cofactor (i j : I) :
    read (diagStep n) s (cofE i j) = delta i j := by
  fin_cases i <;> fin_cases j <;> simp +decide [cofE, read_mul, read_minus, metric, delta]

private theorem gradient (r : Radius) (a i j : I) :
    read (diagStep n) s (dq r a i j) = 0 := by
  simp [dq, symField, read_mul, read_add, read_diff, read_letter, diagStep]

private theorem gamma (r : Radius) (k i j : I) :
    read (diagStep n) s (gammaE r k i j) = 0 := by
  simp only [gammaE, firstE, read_total, read_mul, read_add, read_minus,
    gradient, add_zero, sub_zero, mul_zero, sum_const_zero]

include h

private theorem connection_zero (a l i j : I) :
    read (diagStep n) s (firstWith L a l i j) = 0 := by
  simp only [firstWith, read_mul, read_add, read_minus,
    (h.cancels _ _ _ _).value, add_zero, sub_zero, mul_zero]

private theorem connection_first (a l i j : I) :
    firstVariation v s (firstWith L a l i j) = read v s (firstWith L a l i j) := by
  simp only [firstWith, first_mul, first_coeff, zero_mul, zero_add, first_add, first_sub,
    h.linear, read_mul, read_half, read_add, read_minus]

private theorem gamma_zero (a k i j : I) :
    read (diagStep n) s (gammaWith L a k i j) = 0 := by
  simp only [gammaWith, read_total, read_mul, read_minus, h.connection_zero s,
    gradient, zero_mul, sum_const_zero, mul_zero, sub_zero]

private theorem gamma_first (a k i j : I) :
    firstVariation v s (gammaWith L a k i j) = read v s (firstWith L a k i j) := by
  simp only [gammaWith, first_total, first_mul, first_sub, read_total, read_mul, read_minus,
    h.connection_zero s, h.connection_first v s, gradient, gamma, zero_mul, mul_zero,
    sum_const_zero, sub_zero, zero_add, add_zero, cofactor, determinant, delta,
    ite_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem ricci_zero (i j : I) :
    read (diagStep n) s (ricciWith L i j) = 0 := by
  simp only [ricciWith, read_total, read_add, read_mul, read_minus, h.gamma_zero s, gamma,
    mul_zero, add_zero, sum_const_zero, sub_zero]

private theorem ricci_first (i j : I) :
    firstVariation v s (ricciWith L i j) =
      ∑ k, (read v s (firstWith L k k i j) - read v s (firstWith L i k j k)) := by
  simp only [ricciWith, first_total, first_add, first_mul, first_sub,
    read_total, h.gamma_first v s, gamma, zero_mul, mul_zero, add_zero, sum_const_zero, sub_zero]

theorem potential_zero : read (diagStep n) s (potentialWith L) = 0 := by
  simp only [potentialWith, pairE, read_minus, read_coeff, map_zero, read_total, read_mul,
    h.ricci_zero s, mul_zero, sum_const_zero, sub_zero]

theorem potential_first :
    firstVariation v s (potentialWith L) = curvatureLinear L v s := by
  simp only [potentialWith, pairE, first_sub, first_coeff, first_total, first_mul, cofactor,
    h.ricci_zero s, mul_zero, zero_mul, zero_add, h.ricci_first v s, delta, ite_mul, one_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [sum_sub_distrib, zero_sub, neg_sub]
  nth_rw 2 [sum_comm]
  rw [← sum_sub_distrib, curvatureLinear]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [firstWith, read_mul, read_half, read_add, read_minus]
  rw [h.symm v s i k k i]
  ring

theorem potential_cancels : Cancels n (potentialWith L) where
  value s := h.potential_zero s
  linear u := by
    have hz (a b i j : I) : ∑ s, read u s (L a b i j) = 0 := by
      simpa only [h.linear] using (h.cancels a b i j).linear u
    simp only [h.potential_first u, curvatureLinear]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [sum_sub_distrib, hz, hz, sub_zero]

end SecondStencil

#print axioms curvatureLinear
#print axioms SecondStencil.potential_zero
#print axioms SecondStencil.potential_first
#print axioms SecondStencil.potential_cancels

end ADM.Split.Laplace
