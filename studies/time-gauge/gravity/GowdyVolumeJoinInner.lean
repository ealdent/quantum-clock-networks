import GowdyVolumeJoinBase

/-! # Preservation of inner products and product preparations -/

noncomputable section
namespace ADM.Gowdy.VolumeJoin
open VolumeRotor VolumeTrial VolumeSeam
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))

theorem tensor_inner (x : Space N m) (y : Space M m) (x' : Space N m) (y' : Space M m) :
    ⟪tensor e x y,tensor e x' y'⟫_ℂ = ⟪x,x'⟫_ℂ * ⟪y,y'⟫_ℂ := by
  have hs := Equiv.sum_comp (splitConfig (m := m) e)
    (fun z => ⟪x z.1,x' z.1⟫_ℂ * ⟪y z.2,y' z.2⟫_ℂ)
  rw [Fintype.sum_prod_type] at hs
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro c _
  change ⟪x (splitConfig e c).1 * y (splitConfig e c).2,
    x' (splitConfig e c).1 * y' (splitConfig e c).2⟫_ℂ = _
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem tensor_norm (x : Space N m) (y : Space M m) :
    ‖tensor e x y‖ = ‖x‖ * ‖y‖ := by
  have he := tensor_inner e x y x y
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact_mod_cast he

theorem tensor_product (δ η : ℝ) :
    tensor e (product N m δ η) (product M m δ η) = product (N+M) m δ η := by
  ext c
  rw [tensor_apply,product_apply,product_apply,product_apply,← Complex.ofReal_mul]
  have he := Equiv.prod_comp e (fun i => profile δ η (c i))
  rw [Fintype.prod_sum_type] at he
  exact congrArg Complex.ofReal he

theorem tensor_state (δ η hbar : ℝ) :
    tensor e (state N m δ η hbar).val (state M m δ η hbar).val =
      (state (N+M) m δ η hbar).val := by
  ext c
  rw [tensor_apply,state_apply,state_apply,state_apply,
    ← product_apply,← product_apply,← product_apply,
    ← tensor_product e,tensor_norm,tensor_apply,Complex.ofReal_mul,mul_inv]
  ring

#print axioms tensor_inner
#print axioms tensor_norm
#print axioms tensor_product
#print axioms tensor_state

end ADM.Gowdy.VolumeJoin
