import SplitMomentRow

/-! # From the cell estimate to the normalized spatial average -/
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

variable {E : Type} [Ring E] [Algebra ℂ E]

theorem square_sum (L : E →ₗ[ℂ] ℂ) (a : Site n → ℂ) (G : Site n → E) :
    L (((Real.sqrt (count n) : ℂ)⁻¹ • (∑ s, a s • G s)) *
       ((Real.sqrt (count n) : ℂ)⁻¹ • (∑ s, a s • G s))) =
    (count n:ℂ)⁻¹ * ∑ x, ∑ y, a x * (a y * L (G x * G y)) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,←sq,inv_pow,←Complex.ofReal_pow,
    Real.sq_sqrt (count_pos n).le, map_smul, smul_eq_mul, Finset.sum_mul_sum]
  simp only [map_sum,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_bound (a : Site n → ℂ) (p : Site n → Site n → ℂ) (d : ℂ)
    {M U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (ha : ∀ y, ‖a y‖ ≤ M)
    (h : ∀ x y, ‖p x y - (if x = y then d else 0)‖ ≤ U ∧
      (y ∉ overlaps x → ‖p x y‖ ≤ B / (count n)^2)) :
    ‖(count n:ℂ)⁻¹ * ∑ x, ∑ y, a x * (a y * p x y) -
      ((count n:ℂ)⁻¹ * ∑ x, a x^2) * d‖ ≤ M^2 * (729 * U + B / count n) := by
  have hp := count_pos n
  rw [mul_assoc,←mul_sub,Finset.sum_mul,←Finset.sum_sub_distrib,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  let b := M^2 * (729 * U + B / count n)
  calc
    _ ≤ (count n)⁻¹ * ∑ _ : Site n, b := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
        (by positivity)
      exact row x (p x) a d hU hB ha (fun y => (h x y).1) (fun y => (h x y).2)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,card_site,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

#print axioms square_sum
#print axioms average_bound

end ADM.Split.Moment
