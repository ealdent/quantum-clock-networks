import GowdyArealSumBase

/-! # Strong continuity across external parameters and decomposable unitaries

Use the given measurable fibre action at each parameter, since the
representative of an L² class may vary on a parameter-dependent null set.
-/
noncomputable section
namespace ADM.Gowdy.ArealSum
open History MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem contract_tendsto {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated]
    {A : ι → ℝ → E →L[ℂ] E} {B : ℝ → E →L[ℂ] E}
    (ha : ∀ i, Continuous (fun p : ℝ × E => A i p.1 p.2)) (na : ∀ i l v, ‖A i l v‖ ≤ ‖v‖)
    (hb : Continuous (fun p : ℝ × E => B p.1 p.2)) (nb : ∀ l v, ‖B l v‖ ≤ ‖v‖)
    (hc : ∀ᵐ l ∂(volume : Measure ℝ), ∀ v, Tendsto (fun i => A i l v) f (𝓝 (B l v)))
    (x : Kin E) :
    Tendsto (fun i => contract (A i) (ha i) (na i) x) f (𝓝 (contract B hb nb x)) := by
  let F := fun i l => ‖A i l (x l) - B l (x l)‖ ^ 2
  have hm (i : ι) : AEStronglyMeasurable (F i) (volume : Measure ℝ) := by
    have a := (Lp.memLp _).ae_eq (contract_ae _ (ha i) (na i) x)
    have b := (Lp.memLp _).ae_eq (contract_ae _ hb nb x)
    exact (((a.1.sub b.1).norm.aemeasurable).pow_const 2).aestronglyMeasurable
  have hd (i : ι) (l : ℝ) : ‖F i l‖ ≤ 4 * ‖x l‖^2 := by
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have k := (norm_sub_le (A i l (x l)) (B l (x l))).trans (add_le_add (na i l _) (nb l _))
    exact (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq (by ring)
  have hi : Integrable (fun l => ‖x l‖^2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have ht : Tendsto (fun i => ∫ l : ℝ, F i l) f (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun l => 4 * ‖x l‖^2)
      (Eventually.of_forall hm)
      (Eventually.of_forall fun i => Eventually.of_forall (hd i)) (hi.const_mul 4) ?_
    filter_upwards [hc] with l h
    simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      using ((h (x l)).sub_const (B l (x l))).norm.pow 2
  rw [integral_zero] at ht
  have hs : Tendsto (fun i => ‖contract (A i) (ha i) (na i) x - contract B hb nb x‖^2)
      f (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (contract (A i) (ha i) (na i) x) (contract B hb nb x),
      contract_ae _ (ha i) (na i) x,contract_ae _ hb nb x] with l h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem contract_joint {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    (A : ι → ℝ → E →L[ℂ] E) (ha : ∀ i, Continuous (fun p : ℝ × E => A i p.1 p.2))
    (na : ∀ i l v, ‖A i l v‖ ≤ ‖v‖) (hc : ∀ l v, Continuous (fun i => A i l v)) :
    Continuous (fun p : ι × Kin E => contract (A p.1) (ha p.1) (na p.1) p.2) := by
  refine joint_of_strong (fun i => contract (A i) (ha i) (na i)) ?_ ?_
  · intro x
    exact continuous_iff_continuousAt.mpr fun i =>
      contract_tendsto ha na (ha i) (na i) (Eventually.of_forall fun l v =>
        (hc l v).tendsto i) x
  · intro i x
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [contract_ae _ (ha i) (na i) x] with l h
    rw [h]
    exact na _ _ _

theorem strong_symm {ι : Type*} [TopologicalSpace ι] (U : ι → Op E)
    (h : ∀ v, Continuous (fun i => U i v)) (v : E) :
    Continuous (fun i => (U i).symm v) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp
    ((h ((U t).symm v)).tendsto t)).congr fun i => ?_
  rw [← (U i).isometry.dist_eq ((U i).symm v) ((U t).symm v),
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,dist_comm]

section Unitary
variable (U : ℝ → Op E) (h : ∀ v, Continuous (fun l => U l v))

private def maps (l : ℝ) : E →L[ℂ] E := (U l).toLinearIsometry.toContinuousLinearMap

private theorem maps_bound (l : ℝ) (v : E) : ‖maps U l v‖ ≤ ‖v‖ :=
  ((U l).norm_map v).le

include h in
private theorem maps_joint : Continuous (fun p : ℝ × E => maps U p.1 p.2) :=
  joint_of_strong (maps U) h (maps_bound U)

private def iso : Kin E →ₗᵢ[ℂ] Kin E where
  __ := (contract (maps U) (maps_joint U h) (maps_bound U)).toLinearMap
  norm_map' x := by
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [contract_ae _ (maps_joint U h) (maps_bound U) x] with l hl
    exact (congrArg norm hl).trans ((U l).norm_map _)

private theorem iso_ae (x : Kin E) : ⇑(iso U h x) =ᵐ[volume] fun l => U l (x l) :=
  contract_ae _ (maps_joint U h) (maps_bound U) x

/-- The direct integral of a strongly continuous family of unitaries. -/
def act : Op (Kin E) :=
  LinearIsometryEquiv.ofSurjective (iso U h) (by
    intro x
    let V := fun l => (U l).symm
    have hv : ∀ v, Continuous (fun l => V l v) := strong_symm U h
    refine ⟨iso V hv x,?_⟩
    apply Lp.ext
    filter_upwards [iso_ae U h (iso V hv x),iso_ae V hv x] with l hl hq
    exact hl.trans (by rw [hq]; exact (U l).apply_symm_apply _))

theorem act_ae (x : Kin E) : ⇑(act U h x) =ᵐ[volume] fun l => U l (x l) :=
  iso_ae U h x

theorem act_symm : (act U h).symm = act (fun l => (U l).symm) (strong_symm U h) := by
  ext1 x
  apply (act U h).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [act_ae U h (act _ (strong_symm U h) x),
    act_ae _ (strong_symm U h) x] with l hl hq
  rw [hl,hq,LinearIsometryEquiv.apply_symm_apply]

end Unitary

theorem act_joint {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    (U : ι → ℝ → Op E) (h : ∀ i v, Continuous (fun l => U i l v))
    (hc : ∀ l v, Continuous (fun i => U i l v)) :
    Continuous (fun p : ι × Kin E => act (U p.1) (h p.1) p.2) :=
  contract_joint (fun i => maps (U i)) (fun i => maps_joint (U i) (h i))
    (fun i => maps_bound (U i)) hc

#print axioms contract_tendsto
#print axioms contract_joint
#print axioms strong_symm
#print axioms act
#print axioms act_ae
#print axioms act_symm
#print axioms act_joint

end ADM.Gowdy.ArealSum
