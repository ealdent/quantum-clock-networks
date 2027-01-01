import DensityCovModels

/-! # Uniqueness of the half-density Hilbert realization -/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace UniformSpace Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j : R →ₗ[ℝ] E}

private theorem normalized_norm (H : Invariant (1/2) j) (hne : j ≠ 0) (x : Test) :
    ‖‖j 1‖⁻¹ • j (read x)‖ = ‖x‖ := by
  have hp : 0 < ‖j 1‖ := norm_pos_iff.mpr fun h => hne (H.unit_detects h)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  apply mul_left_cancel₀ hp.ne'
  rw [mul_inv_cancel_left₀ hp.ne']
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _))).mp
  rw [mul_pow,H.half_norm,← real_inner_self_eq_norm_sq x,inner_test]

private def normalized (H : Invariant (1/2) j) (hne : j ≠ 0) : Test →ₗᵢ[ℝ] E where
  toLinearMap := ‖j 1‖⁻¹ • j.comp read
  norm_map' := normalized_norm H hne

variable [CompleteSpace E]

/-- Every nonzero half-density realization extends after normalization to
one and only one isometry from the mean-square completion. -/
theorem Invariant.half_factor (H : Invariant (1/2) j) (hne : j ≠ 0) :
    ∃! U : Space →ₗᵢ[ℝ] E, ∀ f : R, U (embed f) = ‖j 1‖⁻¹ • j f := by
  let T := normalized H hne
  have hd : DenseRange includeTest.toContinuousLinearMap := Completion.denseRange_coe
  let A := T.toContinuousLinearMap.extend includeTest.toContinuousLinearMap hd
    includeTest.isometry.isUniformInducing
  have he (x : Test) : A (includeTest x) = T x :=
    ContinuousLinearMap.extend_eq _ _ _ _ x
  have ha (x : Space) : ‖A x‖ = ‖x‖ := by
    refine hd.induction_on x (isClosed_eq A.continuous.norm continuous_norm) ?_
    intro y
    change ‖A (includeTest y)‖ = ‖includeTest y‖
    rw [he,T.norm_map,includeTest.norm_map]
  let U : Space →ₗᵢ[ℝ] E := ⟨A.toLinearMap,ha⟩
  have hu (f : R) : U (embed f) = ‖j 1‖⁻¹ • j f := he (write f)
  refine ⟨U,hu,?_⟩
  intro V hv
  exact DFunLike.coe_injective (embed_dense.equalizer V.continuous U.continuous
    (funext fun f => (hv f).trans (hu f).symm))

/-- A dense image upgrades the normalized isometry to an equivalence. -/
theorem Invariant.half_equiv (H : Invariant (1/2) j) (hne : j ≠ 0) (hd : DenseRange j) :
    ∃ U : Space ≃ₗᵢ[ℝ] E, ∀ f : R, j f = ‖j 1‖ • U (embed f) := by
  obtain ⟨U,hu,_⟩ := H.half_factor hne
  have hp : ‖j 1‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hne (H.unit_detects h)
  have e (f : R) : j f = ‖j 1‖ • U (embed f) := by rw [hu,smul_inv_smul₀ hp]
  have hs : Function.Surjective U := by
    intro y
    refine hd.induction_on (p := fun z => z ∈ Set.range U) y
      U.isometry.isClosedEmbedding.isClosed_range ?_
    intro f
    exact ⟨‖j 1‖ • embed f, (map_smul U _ _).trans (e f).symm⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U hs,e⟩

#print axioms Invariant.half_factor
#print axioms Invariant.half_equiv
end ADM.Quantum.DensityCov
