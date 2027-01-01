import SplitSqueezeBandMass

/-! # A common scale from arbitrarily small to arbitrarily large local fluctuations -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}

theorem dominates (n : ℕ) (d r : ℝ) : cost n d + kineticCost n d r ≤ size n d r := by
  have := density_nonneg n d
  exact add_le_add (le_mul_of_one_le_right (cost_nonneg n d)
    (le_add_of_nonneg_right (by positivity))) (le_mul_of_one_le_right (kineticCost_nonneg n d r)
    (le_add_of_nonneg_right (by positivity)))

theorem size_pos (n : ℕ) {d : ℝ} (hd : d ≠ 0) (r : ℝ) : 0 < size n d r := by
  have hC := count_pos n
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (show 0 < cost n d by unfold cost; positivity)
    (kineticCost_nonneg n d r)) (dominates _ _ _)

theorem expansion (n : ℕ) (d r : ℝ) :
    size n d r * Real.sqrt (count n) =
      r^2 * budget n d 4 + ((n+1:ℕ):ℝ)^2 * budget n d 3 := by
  unfold size cost kineticCost budget density
  have he := Real.sq_sqrt (count_pos n).le
  linear_combination (d^2 * ((n+1:ℕ):ℝ)^2 * (1 + (d^2 * count n)^3) +
    r^2 * d^2 * (1 + (d^2 * count n)^4)) * he

theorem block_mass : ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (d r : ℝ) (x : Stage j),
    mass (block j d r x) ≤ B * (size (W.index j) d r * Real.sqrt (count (W.index j))) := by
  obtain ⟨C,hC,h⟩ := mass_bounds
  refine ⟨2^10*C,by positivity,?_⟩
  intro j d r x
  have hk := tail_mass d 4 (kinetic_degree x)
  have hp := tail_mass d 3 (potential_degree x)
  have hc := h _ x
  rw [block,mass_plus,mass_scale,abs_of_nonneg (sq_nonneg r),expansion,mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc.1 (by positivity)) (budget_nonneg _ _ _))) (sq_nonneg r)).trans_eq ?_
    ring
  · refine (hp.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (show (2:ℝ)^(2*(3+1)) ≤ 2^10 by norm_num) hc.2
        (mass_nonneg _) (by positivity)) (budget_nonneg _ _ _))).trans_eq ?_
    ring

#print axioms dominates
#print axioms size_pos
#print axioms expansion
#print axioms block_mass

end ADM.Split.Squeeze.Band
