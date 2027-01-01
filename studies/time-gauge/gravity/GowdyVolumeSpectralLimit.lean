import GowdyVolumeSpectralRep

/-! # Increasing unions by strong convergence

The squared distance between two ordered projections on a given input
is the difference of their scalar masses. This makes the increasing net
of projections strongly Cauchy. Its strong limit still represents the union. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Family

variable {F : Family E} {S T : Set ℝ} {A B : E →L[ℂ] E}

namespace Represents

variable {ι : Type*} [SemilatticeSup ι]
  [(atTop : Filter ι).IsCountablyGenerated]
  {U : ι → Set ℝ} {Q : ι → E →L[ℂ] E}

theorem mass_tendsto (hq : ∀ i, F.Represents (U i) (Q i)) (hm : Monotone U)
    (x : E) : Tendsto (fun i => ‖Q i x‖^2) atTop (𝓝 ((F.μ x).real (⋃ i, U i))) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (F.μ x) (⋃ i, U i))).comp
    (tendsto_measure_iUnion_atTop hm)
  exact ht.congr fun i => ((hq i).mass x).symm

variable [Nonempty ι]

theorem cauchy (hq : ∀ i, F.Represents (U i) (Q i)) (hm : Monotone U)
    (x : E) : CauchySeq (fun i => Q i x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  let m := (F.μ x).real (⋃ i, U i)
  obtain ⟨i,hi⟩ := ((mass_tendsto hq hm x).eventually
    (lt_mem_nhds (show m - ε^2 < m from sub_lt_self _ (sq_pos_of_pos hε)))).exists
  refine ⟨i,?_⟩
  intro j hij
  have hj : ‖Q j x‖^2 ≤ m := by
    rw [(hq j).mass]
    exact measureReal_mono (subset_iUnion U j)
  have hd : dist (Q j x) (Q i x)^2 = ‖Q j x‖^2 - ‖Q i x‖^2 := by
    rw [dist_eq_norm]
    exact ((hq i).projection.difference (hq j).projection ((hq i).le (hq j) (hm hij))).2 x
  change m - ε^2 < ‖Q i x‖^2 at hi
  change dist (Q j x) (Q i x) < ε
  nlinarith

private theorem strong_limit (hq : ∀ i, F.Represents (U i) (Q i)) (hm : Monotone U) :
    ∃ B : E →L[ℂ] E, ∀ x, Tendsto (fun i => Q i x) atTop (𝓝 (B x)) := by
  choose b hb using fun x => cauchySeq_tendsto_of_complete (cauchy hq hm x)
  let A : E →ₗ[ℂ] E :=
    { toFun := b
      map_add' x y := tendsto_nhds_unique (hb (x+y))
        (((hb x).add (hb y)).congr fun i => (map_add (Q i) x y).symm)
      map_smul' c x := tendsto_nhds_unique (hb (c • x))
        (((hb x).const_smul c).congr fun i => (map_smul (Q i) c x).symm) }
  have he (x : E) : ‖A x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact le_of_tendsto (hb x).norm (Eventually.of_forall fun i => (hq i).projection.contraction x)
  exact ⟨A.mkContinuous 1 he,hb⟩

omit [(atTop : Filter ι).IsCountablyGenerated] in
private theorem limit_self (hq : ∀ i, F.Represents (U i) (Q i))
    (hb : ∀ x, Tendsto (fun i => Q i x) atTop (𝓝 (B x))) : IsSelfAdjoint B := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ
  refine tendsto_nhds_unique ((hb x).inner (𝕜 := ℂ) tendsto_const_nhds) ?_
  exact ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (hb y)).congr
    fun i => ((hq i).projection.symmetric x y).symm

omit [(atTop : Filter ι).IsCountablyGenerated] in
private theorem limit_idem (hq : ∀ i, F.Represents (U i) (Q i)) (hm : Monotone U)
    (hb : ∀ x, Tendsto (fun i => Q i x) atTop (𝓝 (B x))) (x : E) :
    B (B x) = B x := by
  have he (i : ι) : B (Q i x) = Q i x := by
    refine tendsto_nhds_unique (hb (Q i x)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with j hij
    exact ((hq i).nested (hq j) (hm hij) x).2.symm
  exact tendsto_nhds_unique ((B.continuous.tendsto _).comp (hb x))
    ((hb x).congr fun i => (he i).symm)

theorem increasing (hq : ∀ i, F.Represents (U i) (Q i)) (hm : Monotone U)
    (hu : MeasurableSet (⋃ i, U i)) :
    ∃ B : E →L[ℂ] E, F.Represents (⋃ i, U i) B ∧
      ∀ x, Tendsto (fun i => Q i x) atTop (𝓝 (B x)) := by
  obtain ⟨B,hb⟩ := strong_limit hq hm
  refine ⟨B,⟨hu,⟨limit_self hq hb,limit_idem hq hm hb⟩,?_,?_⟩,hb⟩
  · intro t x
    exact tendsto_nhds_unique (((F.P t).continuous.tendsto _).comp (hb x))
      ((hb (F.P t x)).congr fun i => ((hq i).commute t x).symm)
  intro x
  exact tendsto_nhds_unique ((hb x).norm.pow 2) (mass_tendsto hq hm x)

#print axioms mass_tendsto
#print axioms cauchy
#print axioms increasing

end Represents
end Family
end ADM.Gowdy.VolumeSpectral
