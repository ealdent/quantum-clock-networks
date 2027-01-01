import LapseBudgetEdge

/-! # The kinetic double commutator forces a large weighted response -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}

theorem contact_weight (hc : s.Contact b) (hb : 0 < b) (C : ℝ) (k : Mode) :
    C*b*cost (height k) ≤ weight (height k)*power (s.unit k) +
      weight (height k)*power (s.back k) + C^2*power (s.mark k) := by
  let R := power (s.unit k)+power (s.back k)
  have hr := s.lower hc hb (k:=k) (R:=R) (le_add_of_nonneg_right (power_nonneg _))
    (le_add_of_nonneg_left (power_nonneg _))
  have hw : cost (height k)^2 = weight (height k) := by
    rw [cost,div_pow,one_pow,← pow_mul]
    rfl
  have hs := mul_le_mul_of_nonneg_left hr
    (mul_nonneg (sq_nonneg C) (weight_pos (height_pos k)).le)
  have ht := sq_nonneg (weight (height k)*R-C^2*power (s.mark k))
  rw [← mul_add]
  change _ ≤ weight (height k)*R + _
  apply le_of_sq_le_sq _ (add_nonneg
    (mul_nonneg (weight_pos (height_pos k)).le (add_nonneg (power_nonneg _) (power_nonneg _)))
    (mul_nonneg (sq_nonneg _) (power_nonneg _)))
  rw [mul_pow,hw]
  linarith only [ht,hs]

theorem Allowance.lower (h : Allowance s f A) (hc : s.Contact b) (hb : 0 < b)
    (n : ℕ) (C : ℝ) :
    C*b * (∑ k ∈ cube n, cost (height k)) ≤
      (∑ k ∈ cube n, weight (height k)*power (s.unit k)) +
      (A*(∑ k ∈ cube n, cost (height k)) + ∑ k ∈ cube n, f k) +
      C^2 * (∑ k ∈ cube n, power (s.mark k)) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (contact_weight hc hb C k).trans
    (add_le_add (add_le_add le_rfl (h.back k)) le_rfl)
#print axioms contact_weight
#print axioms Allowance.lower

end ADM.LapseShell.Budget
