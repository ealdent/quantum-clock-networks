import TorusGravitonEdgeTail

/-! # Second moment error of the finite taper -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

open Sample (ev)

theorem moment_square_bound (i : Site) (L : ℕ) (hx : ‖x‖ = 1) :
    ‖moment L 2 (unitEntry i x.val) - ⟪x,(shift i L ^ 2) x⟫_ℂ‖ ≤
      1 - ev x (diag i L) + (1/(L:ℝ))/2 := by
  rw [moment_difference]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    (weighted_entries i L (show 1 ≤ 2 by omega) hx)
  have h := sub_nonneg.mpr (taper_le L (n+1))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (taper_nn L n) h)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h (taper_le _ _)) (norm_nonneg _)

theorem moment_square (i : Site) (hL : 0 < L) (hx : ‖x‖ = 1) :
    ‖moment L 2 (unitEntry i x.val) - ⟪x,(shift i L ^ 2) x⟫_ℂ‖ ≤
      1 - ev x (diag i L) + 1/(L:ℝ) := by
  exact (moment_square_bound i L hx).trans (add_le_add le_rfl
    (half_le_self (one_div_pos.mpr (Nat.cast_pos.mpr hL)).le))

theorem moment_zero (i : Site) (L : ℕ) (x : ↥neutral) :
    moment L 0 (unitEntry i x.val) = (ev x (diag i L):ℂ) := by
  rw [diag_sum,moment,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Nat.add_zero,Complex.ofReal_mul,entry_diag,entry_inner,inner_self_eq_norm_sq_to_K]
  simp

#print axioms moment_square_bound
#print axioms moment_square
#print axioms moment_zero

end ADM.Quantum.Osgood.Pair.Edge
