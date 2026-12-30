import GowdyOperatorBurst

/-!
# Isometric inclusion of the countable physical pair sector
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

theorem pair_series (v : Pairs) : Summable fun i => v i • physicalPair i :=
  (physicalPair_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable v).mpr
    (pairs_summable v)

/-- This map lies in the actual product representation with the residual
constraint imposed. Its image is only the single excited pair sector. -/
def pairEmbedding : Pairs →ₗᵢ[ℂ] fixed where
  toFun v := ∑' i, v i • physicalPair i
  map_add' v w := by
    rw [← (pair_series v).tsum_add (pair_series w)]
    refine tsum_congr fun i => ?_
    rw [Measure.ae_count_iff.mp (Lp.coeFn_add v w) i,Pi.add_apply,add_smul]
  map_smul' c v := by
    dsimp only [RingHom.id_apply]
    rw [← (pair_series v).tsum_const_smul c]
    refine tsum_congr fun i => ?_
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c v) i,Pi.smul_apply,smul_eq_mul,smul_smul]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pairs_norm]
    refine tendsto_nhds_unique ((pair_series v).hasSum.tendsto_sum_nat.norm.pow 2) ?_
    refine (pairs_summable v).hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun N => ?_)
    exact (physicalPair_orthonormal.orthogonalFamily.norm_sum v (Finset.range N)).symm

theorem pairEmbedding_sum (v : Pairs) :
    HasSum (fun i => v i • physicalPair i) (pairEmbedding v) := (pair_series v).hasSum

theorem pairEmbedding_component (v : Pairs) (i : ℕ) :
    ⟪physicalPair i,pairEmbedding v⟫_ℂ = v i := by
  have h := (pairEmbedding_sum v).mapL (innerSL ℂ (physicalPair i))
  change HasSum (fun j => ⟪physicalPair i,v j • physicalPair j⟫_ℂ)
    ⟪physicalPair i,pairEmbedding v⟫_ℂ at h
  rw [← h.tsum_eq,tsum_eq_single i]
  · rw [inner_smul_right,orthonormal_iff_ite.mp physicalPair_orthonormal,if_pos rfl,mul_one]
  · intro j hj
    rw [inner_smul_right,orthonormal_iff_ite.mp physicalPair_orthonormal,if_neg hj.symm,mul_zero]

theorem pairEmbedding_orthogonal (v : Pairs) : ⟪Physical.vacuum,pairEmbedding v⟫_ℂ = 0 := by
  have h := (pairEmbedding_sum v).mapL (innerSL ℂ Physical.vacuum)
  change HasSum (fun j => ⟪Physical.vacuum,v j • physicalPair j⟫_ℂ)
    ⟪Physical.vacuum,pairEmbedding v⟫_ℂ at h
  have e (j : ℕ) : ⟪Physical.vacuum,physicalPair j⟫_ℂ = 0 := vacuum_orthogonal j
  rw [← h.tsum_eq]
  simp only [inner_smul_right,e,mul_zero,tsum_zero]

#print axioms pair_series
#print axioms pairEmbedding
#print axioms pairEmbedding_sum
#print axioms pairEmbedding_component
#print axioms pairEmbedding_orthogonal
end ADM.Gowdy.Operator
