import GowdyVolumeMinBase

/-! # A diamagnetic inequality for both cyclic rotor coordinates

The centered momentum samples two translated configurations.
The reverse triangle inequality applies before the diagonal weight.
It holds for both directions of motion and every mesh. -/

noncomputable section
namespace ADM.Gowdy.VolumeMin
open VolumeProp VolumeGraph VolumeRotor VolumeSubtract
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m]
  (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

private theorem norm_le {x y : Space N m} (h : ∀ c, ‖x c‖ ≤ ‖y c‖) : ‖x‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum (fun c _ => pow_le_pow_left₀ (norm_nonneg _) (h c) 2)

theorem momentum_point (i : ZMod N) (u : ZMod m × ZMod m) (x : Space N m) (c : Config N m) :
    ‖momentum δ hbar i u (modulus x) c‖ ≤ ‖momentum δ hbar i u x c‖ := by
  rw [momentum_apply,momentum_apply,norm_mul _ (_ - _),norm_mul _ (x _ - _)]
  exact mul_le_mul_of_nonneg_left (modulus_difference x _ _) (norm_nonneg _)

theorem down_bound (i : ZMod N) (x : Space N m) :
    ‖(A).down i ((A).M i (modulus x))‖ ≤ ‖(A).down i ((A).M i x)‖ := by
  apply norm_le
  intro c
  rw [down_apply,down_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (momentum_point η hbar i (0,1) x c) (norm_nonneg _)

theorem q_bound (i : ZMod N) (x : Space N m) :
    ‖diff (A).q i (modulus x)‖ ≤ ‖diff (A).q i x‖ := by
  apply norm_le
  intro c
  rw [diff_q,diagonal_apply,diagonal_apply,norm_mul,norm_mul,modulus_point]

theorem up_bound (i : ZMod N) (x : Space N m) :
    ‖(A).up i (diff (A).ψ i (modulus x))‖ ≤ ‖(A).up i (diff (A).ψ i x)‖ := by
  apply norm_le
  intro c
  rw [diff_ψ,up_apply,up_apply,diagonal_apply,diagonal_apply]
  simp only [norm_mul,modulus_point,le_refl]

theorem adjusted_site (a t : ℝ) (i : ZMod N) (x : Space N m) :
    siteEnergy (VolumeMoving.adjust (A) a) t i (modulus x) ≤
      siteEnergy (VolumeMoving.adjust (A) a) t i x := by
  have hp : ‖(A).p i (modulus x)‖ ≤ ‖(A).p i x‖ :=
    norm_le fun c => momentum_point δ hbar i (1,0) x c
  simp only [siteEnergy,VolumeMoving.adjust,ContinuousLinearMap.smul_apply,norm_smul]
  refine add_le_add (add_le_add (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) hp 2) ?_) ?_) ?_
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (q_bound δ η hbar i x) (norm_nonneg _)) 2
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (down_bound δ η hbar i x) (norm_nonneg _)) (norm_nonneg _)) 2
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (up_bound δ η hbar i x) (norm_nonneg _)) 2

theorem diamagnetic (a t : ℝ) (x : Space N m) :
    (⟪modulus x,C (VolumeMoving.adjust (A) a) t (modulus x)⟫_ℂ).re ≤
      (⟪x,C (VolumeMoving.adjust (A) a) t x⟫_ℂ).re := by
  rw [C_inner,C_inner]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => adjusted_site δ η hbar a t i x)
    (mul_nonneg (by positivity) (spacing_pos N).le)

#print axioms momentum_point
#print axioms down_bound
#print axioms q_bound
#print axioms up_bound
#print axioms adjusted_site
#print axioms diamagnetic

end ADM.Gowdy.VolumeMin
