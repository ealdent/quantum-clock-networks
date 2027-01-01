import SplitGNS
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Pointwise GNS unitaries on square-integrable sections -/
noncomputable section
namespace ADM.Split.Finite.GNS.Fiber
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- Square-integrable sections over one real orbit with Lebesgue measure. -/
abbrev H := Lp K 2 (volume : Measure ℝ)

abbrev Family := ℝ → (K ≃ₗᵢ[ℂ] K)

def Strong (U : Family) : Prop := ∀ x : K, Continuous (fun t => U t x)

variable {U V : Family}

/-- All fibres have Lipschitz constant one, so strong continuity gives joint continuity. -/
theorem Strong.joint (hU : Strong U) : Continuous (fun p : ℝ × K => U p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  have a : Tendsto (fun p : ℝ × K => p.2) (𝓝 (t, x)) (𝓝 x) := continuous_snd.tendsto _
  have b : Tendsto (fun p : ℝ × K => U p.1 x) (𝓝 (t, x)) (𝓝 (U t x)) :=
    ((hU x).comp continuous_fst).tendsto _
  have h := (tendsto_iff_dist_tendsto_zero.mp a).add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h
  exact (dist_triangle (U p.1 p.2) (U p.1 x) (U t x)).trans_eq
    (congrArg (· + dist (U p.1 x) (U t x)) ((U p.1).isometry.dist_eq p.2 x))

theorem Strong.symm (hU : Strong U) : Strong (fun t => (U t).symm) := by
  intro x
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp
    ((hU ((U t).symm x)).tendsto t)).congr fun s => ?_
  rw [← (U s).isometry.dist_eq ((U s).symm x) ((U t).symm x),
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, dist_comm]

theorem Strong.trans (hU : Strong U) (hV : Strong V) :
    Strong (fun t => (U t).trans (V t)) :=
  fun x => hV.joint.comp (continuous_id.prodMk (hU x))

/-- Strong measurability follows by composition on the product, without a
second-countability assumption on K. -/
theorem Strong.memLp (hU : Strong U) (x : H) :
    MemLp (fun t => U t (x t)) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).congr_norm
    (hU.joint.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (Lp.memLp x).1))
    (Eventually.of_forall fun t => ((U t).norm_map (x t)).symm)

private def lift (U : Family) (hU : Strong U) (x : H) : H :=
  (hU.memLp x).toLp _

private theorem lift_ae (U : Family) (hU : Strong U) (x : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), lift U hU x t = U t (x t) :=
  (hU.memLp x).coeFn_toLp

private def pointwise (U : Family) (hU : Strong U) : H →ₗᵢ[ℂ] H where
  toFun := lift U hU
  map_add' x y := by
    apply Lp.ext
    filter_upwards [lift_ae U hU (x+y), Lp.coeFn_add x y, lift_ae U hU x, lift_ae U hU y,
      Lp.coeFn_add (lift U hU x) (lift U hU y)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, map_add, h₅, Pi.add_apply, h₃, h₄]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [lift_ae U hU (c • x), Lp.coeFn_smul c x, lift_ae U hU x,
      Lp.coeFn_smul c (lift U hU x)] with t h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply, h₁, h₂, Pi.smul_apply, map_smul, h₄, h₃]
  norm_map' x := by
    rw [Lp.norm_def, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [lift_ae U hU x] with t ht
    exact (congrArg norm ht).trans ((U t).norm_map (x t))

private theorem pointwise_inv {U V : Family} (hU : Strong U) (hV : Strong V)
    (h : ∀ t x, V t (U t x) = x) (z : H) :
    pointwise V hV (pointwise U hU z) = z := by
  apply Lp.ext
  filter_upwards [lift_ae V hV (lift U hU z), lift_ae U hU z] with t hv hu
  exact hv.trans (by rw [hu, h])

/-- The decomposable unitary induced by a strongly continuous family. -/
def act (U : Family) (hU : Strong U) : H ≃ₗᵢ[ℂ] H where
  __ := pointwise U hU
  invFun := pointwise (fun t => (U t).symm) hU.symm
  left_inv := pointwise_inv hU hU.symm (fun t x => (U t).symm_apply_apply x)
  right_inv := pointwise_inv hU.symm hU (fun t x => (U t).apply_symm_apply x)

theorem act_ae (U : Family) (hU : Strong U) (x : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), act U hU x t = U t (x t) :=
  lift_ae U hU x

#print axioms H
#print axioms Family
#print axioms Strong
#print axioms Strong.joint
#print axioms Strong.symm
#print axioms Strong.trans
#print axioms Strong.memLp
#print axioms act
#print axioms act_ae

end ADM.Split.Finite.GNS.Fiber
