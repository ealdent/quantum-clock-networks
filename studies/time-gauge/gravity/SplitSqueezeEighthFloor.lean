import SplitSqueezeEighthRead

/-! # A nonzero signal of grid-uniform strength at degree eight -/
noncomputable section
namespace ADM.Split.Squeeze.Eighth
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
open scoped InnerProductSpace

theorem contrast (hn : 20 ≤ n) :
    total n 1 1 - total n 1 0 - total n 0 1 + total n 0 0 =
      3 / (32 * Real.pi ^ 2) * ((n+1:ℕ):ℝ)^2 := by
  simp only [total,←sum_sub_distrib,←sum_add_distrib,four_data hn]
  rw [sum_const,card_univ,nsmul_eq_mul,card_site,mesh]
  have hm := count_pos n
  have hp := Real.pi_pos
  have ht : 0 < ((n+1:ℕ):ℝ) := by positivity
  field_simp
  ring

theorem signal (hn : 20 ≤ n) :
    leading n * (3 / (32 * Real.pi ^ 2) * ((n+1:ℕ):ℝ)^2) ≤
      4 * (bound * Real.sqrt (count n)^9 * ‖Finite.embed (pure n)‖) := by
  have z : |(0:ℝ)| ≤ 1 := by simp
  have u : |(1:ℝ)| ≤ 1 := by simp
  rw [←contrast hn]
  linarith only [(abs_le.mp (total_bound n u u)).2, (abs_le.mp (total_bound n u z)).1,
    (abs_le.mp (total_bound n z u)).1, (abs_le.mp (total_bound n z z)).2]

def coefficient : ℝ := (Nat.factorial 8:ℝ) / 2^8 * (3 / (32 * Real.pi ^ 2))

theorem coefficient_pos : 0 < coefficient := by
  have : 0 < (Nat.factorial 8:ℝ) := by exact_mod_cast Nat.factorial_pos 8
  unfold coefficient
  positivity

/-- This detects the unsqueezed, undisplaced eighth-order symbol. -/
theorem pure_floor (hn : 20 ≤ n) :
    coefficient * (Real.sqrt (count n)^7 * ((n+1:ℕ):ℝ)^2) ≤
      4 * bound * ‖Finite.embed (pure n)‖ := by
  apply le_of_mul_le_mul_left _ (pow_pos (Real.sqrt_pos.mpr (count_pos n)) 9)
  refine le_trans ?_ ((signal hn).trans_eq ?_)
  · unfold coefficient leading
    rw [←Real.sq_sqrt (count_pos n).le]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    exact le_of_eq (by ring)
  · ring

#print axioms contrast
#print axioms signal
#print axioms coefficient_pos
#print axioms pure_floor

end ADM.Split.Squeeze.Eighth
