import GowdyVolumeUVProductBase

/-! # A unitary from the unmodified tensor cutoffs

The adjoint cutoffs satisfy the same tail criterion. Their limit supplies
the inverse, ruling out loss of surjectivity under strong convergence.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open Product (Vacuum Op Word Space Formal ket embed embed_dense embed_sum cutoff cutoff_ket
  cutoff_symm inverse ket_ext change_apply finite_site site Implements Restricted
  tendsto_of_ket cutoff_tendsto)
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem cauchy (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    (x : Space h) : CauchySeq (fun n => cutoff h U n x) := by
  choose y hy using fun f : Word h => cauchySeq_tendsto_of_complete (ket_cauchy h U hu f)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := (embed_dense h).exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht : Tendsto (fun n => cutoff h U n (embed h a)) atTop
      (𝓝 (∑ i ∈ a.support, a i • y i)) := by
    simp_rw [embed_sum, map_sum, map_smul]
    exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.smul (hy i)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  refine (dist_triangle4 _ (cutoff h U m (embed h a)) (cutoff h U n (embed h a)) _).trans_lt ?_
  rw [(cutoff h U m).isometry.dist_eq, (cutoff h U n).isometry.dist_eq, dist_comm (embed h a) x]
  linarith only [ha,hN m hm n hn]

private def limit (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) (x : Space h) :
    Space h := (cauchySeq_tendsto_of_complete (cauchy h U hu x)).choose

private theorem limit_tendsto (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    (x : Space h) : Tendsto (fun n => cutoff h U n x) atTop (𝓝 (limit h U hu x)) :=
  (cauchySeq_tendsto_of_complete (cauchy h U hu x)).choose_spec

private def strong (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) :
    Space h →ₗᵢ[ℂ] Space h where
  toFun := limit h U hu
  map_add' x y := by
    have ht := limit_tendsto h U hu (x + y)
    simp_rw [map_add] at ht
    exact tendsto_nhds_unique ht ((limit_tendsto h U hu x).add (limit_tendsto h U hu y))
  map_smul' c x := by
    have ht := limit_tendsto h U hu (c • x)
    simp_rw [map_smul] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.smul (limit_tendsto h U hu x))
  norm_map' x := by
    have ht := (limit_tendsto h U hu x).norm
    simp only [LinearIsometryEquiv.norm_map] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem limit_move (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    {x : ℕ → Space h} {y : Space h} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => cutoff h U n (x n)) atTop (𝓝 (limit h U hu y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (limit_tendsto h U hu y) (ε/2) (half_pos hε)] with n hn ht
  refine (dist_triangle _ (cutoff h U n y) _).trans_lt ?_
  rw [(cutoff h U n).isometry.dist_eq]
  exact add_halves ε ▸ add_lt_add hn ht

private theorem limit_inverse (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    (x : Space h) : limit h (inverse U) hu.inverse (limit h U hu x) = x := by
  have ht := limit_move h (inverse U) hu.inverse (limit_tendsto h U hu x)
  simp_rw [← cutoff_symm, LinearIsometryEquiv.symm_apply_apply] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The unitary limit with the specified one-site phases. -/
def implement (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) : Op (Space h) :=
  LinearIsometryEquiv.ofLinearIsometry (strong h U hu)
    (strong h (inverse U) hu.inverse).toLinearMap
    (LinearMap.ext fun x => limit_inverse h (inverse U) hu.inverse x)
    (LinearMap.ext fun x => limit_inverse h U hu x)

theorem implement_tendsto (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) (x : Space h) :
    Tendsto (fun n => cutoff h U n x) atTop (𝓝 (implement h U hu x)) :=
  limit_tendsto h U hu x

theorem implement_move (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    {x : ℕ → Space h} {y : Space h} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => cutoff h U n (x n)) atTop (𝓝 (implement h U hu y)) :=
  limit_move h U hu hx

theorem implement_symm (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) :
    (implement h U hu).symm = implement h (inverse U) hu.inverse := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

theorem implement_eq_restricted (h : Vacuum H) (U : ℕ → Op H) (hu : Restricted h U) :
    implement h U (of_restricted hu) = Product.implement h U hu := by
  apply LinearIsometryEquiv.ext
  intro x
  exact tendsto_nhds_unique (implement_tendsto h U _ x) (Product.implement_tendsto h U hu x)

theorem implement_implements (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) :
    Implements h U (implement h U hu) := by
  intro i W W' hw x
  apply tendsto_nhds_unique (implement_tendsto h U hu (site h i W x))
  refine ((site h i W').continuous.continuousAt.tendsto.comp
    (implement_tendsto h U hu x)).congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (finite_site h U i W W' hw (Finset.range n) (Finset.mem_range.mpr hn) x).symm

#print axioms implement
#print axioms implement_tendsto
#print axioms implement_move
#print axioms implement_symm
#print axioms implement_eq_restricted
#print axioms implement_implements

end ADM.Gowdy.VolumeUVProduct
