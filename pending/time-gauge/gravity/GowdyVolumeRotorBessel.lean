import GowdyVolumeRotorBase

/-! # A finite orthogonality bound for mixed differences

For a sum of two-site terms, the adjoint square of each mixed
difference selects only its own link. The adjoint images for distinct
links are orthogonal. This estimate accounts for all links at once.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option maxRecDepth 2600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

theorem orthogonal_square (Q : ι → E) (ho : ∀ i j, i ≠ j → ⟪Q i,Q j⟫_ℂ = 0) :
    ‖∑ i, Q i‖^2 = ∑ i, ‖Q i‖^2 := by
  classical
  have h : ⟪∑ i,Q i,∑ i,Q i⟫_ℂ = ∑ i,⟪Q i,Q i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ho i j hj.symm
  simpa only [map_sum,inner_self_eq_norm_sq] using congrArg RCLike.re h

theorem mixed_bound (X : E) (Y Q : ι → E)
    (hp : ∀ i, ⟪X,Q i⟫_ℂ = ⟪Y i,Y i⟫_ℂ)
    (hb : ∀ i, ‖Q i‖ ≤ 4 * ‖Y i‖)
    (ho : ∀ i j, i ≠ j → ⟪Q i,Q j⟫_ℂ = 0) :
    ∑ i, ‖Y i‖^2 ≤ 16 * ‖X‖^2 := by
  have h : RCLike.re ⟪X,∑ i,Q i⟫_ℂ = ∑ i, ‖Y i‖^2 := by
    rw [inner_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hp,inner_self_eq_norm_sq]
  have hq : ‖∑ i,Q i‖^2 ≤ 16 * ∑ i, ‖Y i‖^2 := by
    rw [orthogonal_square Q ho,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2).trans_eq (by ring)
  have hn := sq_nonneg ‖(16:ℂ) • X - ∑ i, Q i‖
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_left,norm_smul] at hn
  have hh : RCLike.re ((starRingEnd ℂ) 16 * ⟪X, ∑ i, Q i⟫_ℂ) = 16 * ∑ i, ‖Y i‖^2 := by
    rw [← h]
    norm_num
  rw [hh] at hn
  norm_num at hn
  linarith


#print axioms orthogonal_square
#print axioms mixed_bound
end ADM.Gowdy.VolumeRotor
