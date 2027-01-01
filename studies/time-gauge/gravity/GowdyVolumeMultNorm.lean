import GowdyVolumeMultBase

/-! # Norm bounds and adjoints for the volume observables -/
noncomputable section
namespace ADM.Gowdy.VolumeMult
open History MeasureTheory Set Filter VolumeProp VolumeChart VolumeUnitary
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

theorem weight_pointwise (f : ℝ →ᵇ ℂ) (Y : Data G) :
    ∀ᵐ b : ℝ, ‖(weight G f Y).val b‖ = ‖f b‖ * ‖Y.val b‖ := by
  filter_upwards [weight_ae G f Y] with b hb
  rw [hb,norm_smul]

theorem top_pointwise (Y : Data G) : ∀ᵐ b : ℝ, ‖(top G Y).val b‖ ≤ ‖Y.val b‖ := by
  filter_upwards [top_ae G Y] with b hb
  rw [hb]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖(Y.val b).ofLp.1‖^2 + ‖(0:F)‖^2 ≤ ‖(Y.val b).ofLp.1‖^2 + ‖(Y.val b).ofLp.2‖^2
  simp

theorem weight_le (f : ℝ →ᵇ ℂ) (Y : Data G) : ‖weight G f Y‖ ≤ ‖f‖ * ‖Y‖ := by
  change ‖(weight G f Y).val‖ ≤ ‖f‖ * ‖Y.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_pointwise G f Y] with b hb
  rw [hb]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm b) (norm_nonneg _)

theorem top_le (Y : Data G) : ‖top G Y‖ ≤ ‖Y‖ := by
  change ‖(top G Y).val‖ ≤ ‖Y.val‖
  exact Lp.norm_le_norm_of_ae_le (top_pointwise G Y)

theorem weight_norm (f : ℝ →ᵇ ℂ) : ‖weight G f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (weight_le G f)

theorem top_norm : ‖top G‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun Y => (top_le G Y).trans_eq (one_mul _).symm)

theorem weight_adjoint (f : ℝ →ᵇ ℂ) :
    ContinuousLinearMap.adjoint (weight G f) = weight G (star f) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro X Y
  change ⟪(weight G (star f) X).val,Y.val⟫_ℂ = ⟪X.val,(weight G f Y).val⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_ae G (star f) X,weight_ae G f Y] with b hx hy
  rw [hx,hy,inner_smul_left,inner_smul_right,BoundedContinuousFunction.star_apply,
    show conj (star (f b)) = f b from star_star _]

theorem top_adjoint : ContinuousLinearMap.adjoint (top G) = top G := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro X Y
  change ⟪(top G X).val,Y.val⟫_ℂ = ⟪X.val,(top G Y).val⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [top_ae G X,top_ae G Y] with b hx hy
  rw [hx,hy,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪(X.val b).ofLp.1,(Y.val b).ofLp.1⟫_ℂ + ⟪(0:F),(Y.val b).ofLp.2⟫_ℂ =
    ⟪(X.val b).ofLp.1,(Y.val b).ofLp.1⟫_ℂ + ⟪(X.val b).ofLp.2,(0:F)⟫_ℂ
  rw [inner_zero_left,inner_zero_right]

theorem top_sa : IsSelfAdjoint (top G) := top_adjoint G

#print axioms weight_pointwise
#print axioms top_pointwise
#print axioms weight_le
#print axioms top_le
#print axioms weight_norm
#print axioms top_norm
#print axioms weight_adjoint
#print axioms top_adjoint
#print axioms top_sa

end ADM.Gowdy.VolumeMult
