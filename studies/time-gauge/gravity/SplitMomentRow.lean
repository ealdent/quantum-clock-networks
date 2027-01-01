import SplitMomentBase

/-! # Summing the covariance error over near and distant sites -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}

theorem row (x : Site n) (p : Site n → ℂ) (a : Site n → ℂ) (d : ℂ)
    {M U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (ha : ∀ y, ‖a y‖ ≤ M)
    (h₁ : ∀ y, ‖p y - (if x = y then d else 0)‖ ≤ U)
    (h₂ : ∀ y, y ∉ overlaps x → ‖p y‖ ≤ B / (count n)^2) :
    ‖(∑ y, a x * (a y * p y)) - (a x)^2 * d‖ ≤ M^2 * (729 * U + B / count n) := by
  classical
  have hp := count_pos n
  let u (y : Site n) := if y ∈ overlaps x then U else 0
  have he : (∑ y, a x * (a y * p y)) - (a x)^2 * d =
      ∑ y, (a x * a y) * (p y - (if x=y then d else 0)) := by
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite, sq, mul_assoc]
  have hs : (∑ y, (u y + B / (count n)^2)) ≤ 729 * U + B / count n := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_site]
    apply add_le_add
    · have h : ∑ y, u y = ((overlaps x).card:ℝ) * U := by
        unfold u
        rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      rw [h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_overlaps x) hU
    · exact le_of_eq (by field_simp)
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg M)))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [norm_mul, norm_mul]
  have ht : ‖a x‖ * ‖a y‖ ≤ M^2 := by
    rw [sq]
    exact mul_le_mul (ha x) (ha y) (norm_nonneg _) ((norm_nonneg _).trans (ha x))
  refine mul_le_mul ht ?_ (norm_nonneg _) (sq_nonneg _)
  by_cases hy : y ∈ overlaps x
  · simpa [u,hy] using (h₁ y).trans (le_add_of_nonneg_right
      (show 0 ≤ B / count n ^2 by positivity))
  · have hne : x ≠ y := by
      rintro rfl
      exact hy (mem_ball.mpr (Within.refl 4 x))
    simpa [u,hy,hne] using h₂ y hy

#print axioms row

end ADM.Split.Moment
