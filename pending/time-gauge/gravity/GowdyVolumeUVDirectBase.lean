import GowdyProductKernel
import GowdyVolumePropLimit

/-! # Unitary direct integrals for a singular momentum parameter

The fibres may jump at zero and need not be separable. On the punctured line,
strong continuity and unitarity give joint continuity of the evaluation map.
The value at the origin has no effect on vector-valued Lebesgue L².
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open History (Kin Dynamics)
open Product (Op)
open MeasureTheory Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Strong continuity away from the single exceptional momentum. -/
abbrev Regular (U : ℝ → Op E) : Prop :=
  ∀ k : ℝ, k ≠ 0 → ∀ x : E, ContinuousAt (fun j => U j x) k

variable {U V W : ℝ → Op E}

theorem Regular.symm (hu : Regular U) : Regular (fun k => (U k).symm) := by
  intro k hk v
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp
    (hu k hk ((U k).symm v)).tendsto).congr fun j => ?_
  rw [← (U j).isometry.dist_eq ((U j).symm v) ((U k).symm v),
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, dist_comm]

private theorem ae_nonzero : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
  rw [ae_iff]
  simp

theorem Regular.section (hu : Regular U) {x : ℝ → E} (hx : StronglyMeasurable x) :
    AEStronglyMeasurable (fun k => U k (x k)) (volume : Measure ℝ) := by
  let T := ↥{k : ℝ | k ≠ 0}
  let p : ℝ → T := fun k => ⟨if k = 0 then 1 else k, by
    change (if k = 0 then (1:ℝ) else k) ≠ 0
    split
    · exact one_ne_zero
    · assumption⟩
  have hp : Measurable p :=
    (Measurable.ite measurableSet_eq measurable_const measurable_id).subtype_mk
  have hc (v : E) : Continuous (fun j : T => U j.val v) :=
    continuous_iff_continuousAt.mpr fun j =>
      (hu j.val j.property v).comp continuous_subtype_val.continuousAt
  have hj : Continuous (fun z : T × E => U z.1.val z.2) :=
    ArealSum.joint_of_strong (fun j : T => (U j.val).toLinearIsometry.toContinuousLinearMap)
      hc (fun j v => ((U j.val).norm_map v).le)
  refine (hj.comp_stronglyMeasurable
    (hp.stronglyMeasurable.prodMk hx)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_nonzero] with k hk
  simp only [p, if_neg hk]

private theorem mem (hu : Regular U) (x : Kin E) :
    MemLp (fun k => U k (x k)) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).of_le (hu.section (Lp.stronglyMeasurable x))
    (ae_of_all _ fun k => ((U k).norm_map (x k)).le)

private def action (hu : Regular U) (x : Kin E) : Kin E := (mem hu x).toLp _

private theorem action_ae (hu : Regular U) (x : Kin E) :
    ⇑(action hu x) =ᵐ[volume] fun k => U k (x k) := (mem hu x).coeFn_toLp

private theorem action_inv (hu : Regular U) (x : Kin E) :
    action hu.symm (action hu x) = x := by
  apply Lp.ext
  filter_upwards [action_ae hu.symm (action hu x), action_ae hu x] with k h h'
  rw [h,h',LinearIsometryEquiv.symm_apply_apply]

/-- Multiplication by the unitary field, with no regularity required at zero. -/
def direct (U : ℝ → Op E) (hu : Regular U) : Op (Kin E) where
  toFun := action hu
  invFun := action hu.symm
  left_inv := action_inv hu
  right_inv := action_inv hu.symm
  map_add' x y := by
    apply Lp.ext
    filter_upwards [action_ae hu (x+y), action_ae hu x, action_ae hu y,
      Lp.coeFn_add x y, Lp.coeFn_add (action hu x) (action hu y)] with k hz hx hy h h'
    simp only [hz,h,h',Pi.add_apply,hx,hy,map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [action_ae hu (c • x), action_ae hu x, Lp.coeFn_smul c x,
      Lp.coeFn_smul c (action hu x)] with k hz hx h h'
    simp only [hz,h,h',Pi.smul_apply,hx,map_smul,RingHom.id_apply]
  norm_map' x := by
    change ‖action hu x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [action_ae hu x] with k hk
    rw [hk,LinearIsometryEquiv.norm_map]

theorem direct_ae (hu : Regular U) (x : Kin E) :
    ∀ᵐ k : ℝ ∂volume, direct U hu x k = U k (x k) := action_ae hu x

theorem direct_symm (hu : Regular U) :
    (direct U hu).symm = direct (fun k => (U k).symm) hu.symm := by
  ext1 x
  rfl

theorem direct_ext (hu : Regular U) (hv : Regular V)
    (he : ∀ k : ℝ, k ≠ 0 → ∀ y, U k y = V k y) : direct U hu = direct V hv := by
  ext1 x
  apply Lp.ext
  filter_upwards [ae_nonzero,direct_ae hu x,direct_ae hv x] with k hk hu' hv'
  rw [hu',hv',he k hk]

theorem direct_id (hu : Regular U) (hi : ∀ k : ℝ, k ≠ 0 → ∀ y, U k y = y)
    (x : Kin E) : direct U hu x = x := by
  apply Lp.ext
  filter_upwards [ae_nonzero,direct_ae hu x] with k hk h
  rw [h,hi k hk]

theorem direct_comp (hu : Regular U) (hv : Regular V) (hw : Regular W)
    (hc : ∀ k : ℝ, k ≠ 0 → ∀ y, V k (U k y) = W k y) (x : Kin E) :
    direct V hv (direct U hu x) = direct W hw x := by
  apply Lp.ext
  filter_upwards [ae_nonzero,direct_ae hv (direct U hu x),direct_ae hu x,direct_ae hw x]
    with k hk ha hb hc'
  rw [ha,hb,hc',hc k hk]

#print axioms Regular
#print axioms Regular.symm
#print axioms Regular.section
#print axioms direct
#print axioms direct_ae
#print axioms direct_symm
#print axioms direct_ext
#print axioms direct_id
#print axioms direct_comp
end ADM.Gowdy.VolumeUVDirect
