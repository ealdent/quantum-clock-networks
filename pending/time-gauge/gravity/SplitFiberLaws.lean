import SplitFiberBase
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Composition and faithful recovery from localized sections -/
noncomputable section
namespace ADM.Split.Finite.GNS.Fiber
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {U V W : Family}

theorem act_comp (hU : Strong U) (hV : Strong V) (hW : Strong W)
    (h : ∀ t x, W t x = U t (V t x)) (z : H) :
    act W hW z = act U hU (act V hV z) := by
  apply Lp.ext
  filter_upwards [act_ae W hW z, act_ae U hU (act V hV z), act_ae V hV z] with t hw hu hv
  rw [hw, hu, hv, h]

theorem act_trans (hU : Strong U) (hV : Strong V) :
    (act U hU).trans (act V hV) = act (fun t => (U t).trans (V t)) (hU.trans hV) := by
  apply LinearIsometryEquiv.ext
  intro z
  exact (act_comp hV hU (hU.trans hV) (fun _ _ => rfl) z).symm

theorem act_symm (U : Family) (hU : Strong U) :
    (act U hU).symm = act (fun t => (U t).symm) hU.symm := by
  apply LinearIsometryEquiv.ext
  intro z
  rfl

theorem act_symm_ae (U : Family) (hU : Strong U) (z : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), (act U hU).symm z t = (U t).symm (z t) := by
  rw [act_symm]
  exact act_ae _ _ _

theorem act_id (U : Family) (hU : Strong U) (h : ∀ t x, U t x = x) (z : H) :
    act U hU z = z := by
  apply Lp.ext
  filter_upwards [act_ae U hU z] with t ht
  rw [ht, h]

/-- A separate localized test for each vector suffices. No exceptional set
need work simultaneously for all vectors in K. -/
theorem act_eq_iff (hU : Strong U) (hV : Strong V) :
    (∀ z : H, act U hU z = act V hV z) ↔ ∀ t x, U t x = V t x := by
  constructor
  · intro h t x
    let S := Set.Ioo (t-1) (t+1)
    have hs : IsOpen S := isOpen_Ioo
    have ht : t ∈ S := ⟨by linarith, by linarith⟩
    have hm : (volume : Measure ℝ) S ≠ ∞ := by
      rw [show S = Set.Ioo (t-1) (t+1) from rfl, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    let z : H := indicatorConstLp 2 hs.measurableSet hm x
    have hz : ∀ᵐ r ∂(volume.restrict S), z r = x :=
      (ae_restrict_iff' hs.measurableSet).mpr indicatorConstLp_coeFn_mem
    have he : (fun r => U r x) =ᵐ[volume.restrict S] (fun r => V r x) := by
      filter_upwards [hz, ae_restrict_of_ae (act_ae U hU z),
        ae_restrict_of_ae (act_ae V hV z)] with r hr hu hv
      rw [← hr, ← hu, ← hv, h z]
    exact Measure.eqOn_open_of_ae_eq he hs (hU x).continuousOn (hV x).continuousOn ht
  · intro h z
    apply Lp.ext
    filter_upwards [act_ae U hU z, act_ae V hV z] with t hu hv
    rw [hu, hv, h]

theorem act_eq_id_iff (U : Family) (hU : Strong U) :
    (∀ z : H, act U hU z = z) ↔ ∀ t x, U t x = x := by
  let V : Family := fun _ => LinearIsometryEquiv.refl ℂ K
  have hV : Strong V := fun _ => continuous_const
  refine ⟨fun h => ?_, act_id U hU⟩
  exact (act_eq_iff hU hV).mp (fun z => (h z).trans (act_id V hV (fun _ _ => rfl) z).symm)

theorem act_injective (hU : Strong U) (hV : Strong V) (h : act U hU = act V hV) :
    U = V := by
  funext t
  apply LinearIsometryEquiv.ext
  exact (act_eq_iff hU hV).mp (fun z => by rw [h]) t

#print axioms act_comp
#print axioms act_trans
#print axioms act_symm
#print axioms act_symm_ae
#print axioms act_id
#print axioms act_eq_iff
#print axioms act_eq_id_iff
#print axioms act_injective

end ADM.Split.Finite.GNS.Fiber
