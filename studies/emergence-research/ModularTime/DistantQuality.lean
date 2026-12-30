import ModularTime.DistantChain

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Chain (n : ℕ) := Bool × Fin n

def legChange {n : ℕ} (D : ℕ) (x : Chain n → H) (z w : H) :=
  (∑ i : Chain n, (rate (energy n D i.1 (i.2.val+1)) - rate (energy n D i.1 i.2)) *
     ‖x i‖^2) + residual D z w

theorem smallLeg {n D : ℕ} (hn : 0 < n) (hd : 4 < D)
    {x : Chain n → H} {z w : H}
    (h : (∑ i, ‖x i‖^2) + ‖z‖^2 + ‖w‖^2 ≤ 2) :
    |legChange D x z w| ≤ 2*((D:ℝ)/n) + ‖w‖ := by
  have s : 0 ≤ ∑ i, ‖x i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have q : ∑ i, ‖x i‖^2 ≤ 2 := by linarith [sq_nonneg ‖z‖,sq_nonneg ‖w‖]
  unfold legChange
  apply (abs_add_le _ _).trans
  apply add_le_add _ (small (by exact_mod_cast hd) (by linarith))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right q (show 0 ≤ (D:ℝ)/n by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖x i‖),mul_comm (‖x i‖^2)]
  exact mul_le_mul_of_nonneg_right (step hn hd _ _) (sq_nonneg _)

/-- Removing the interior variation, then controlling the cross term with
the old interior. Both estimates are in amplitude, not in probability. -/
theorem leg_reduction {x y j k : H} {t u : ℝ}
    (h₁ : ‖y+k‖ ≤ 1) (h₂ : ‖y‖ ≤ 1) (h₃ : ‖j‖ ≤ 1)
    (h₄ : ‖k-j‖ ≤ 2*t) (h₅ : ‖⟪y-x,j⟫_ℂ‖ ≤ 2*t)
    (h₆ : |‖y‖^2-‖x‖^2| ≤ u) :
    |‖y+k‖^2 - ‖x+j‖^2| ≤ u+10*t := by
  have l : |‖y+k‖ - ‖y+j‖| ≤ 2*t :=
    (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_add_left_eq_sub];exact h₄)
  have m : |‖y+k‖^2 - ‖y+j‖^2| ≤ 6*t := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have a : ‖y+k‖+‖y+j‖ ≤ 3 := by linarith [norm_add_le y j]
    have v := mul_le_mul a l (abs_nonneg _) (by norm_num)
    linarith
  have c := (RCLike.abs_re_le_norm _).trans h₅
  rw [inner_sub_left,map_sub] at c
  have d : |‖y+j‖^2 - ‖x+j‖^2| ≤ u+4*t := by
    rw [norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp c).1,(abs_le.mp c).2,
      (abs_le.mp h₆).1,(abs_le.mp h₆).2])
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp m).1,(abs_le.mp m).2,
    (abs_le.mp d).1,(abs_le.mp d).2])

end ModularTime.Comparison.Probing
end
