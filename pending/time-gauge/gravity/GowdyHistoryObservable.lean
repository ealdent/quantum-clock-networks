import GowdyHistoryQuotient

/-! # Bounded relational observables on kinematical and physical histories

Transport a fibre operator from a specified clock reading to each
history slice. The resulting bounded operator commutes with the joint
clock transformation and descends through the averaged quotient. -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : Dynamics E)
  (r : ℝ) (A : E →L[ℂ] E)

def atReference : E →L[ℂ] E :=
  (D.U r 0).toLinearIsometry.toContinuousLinearMap.comp
    (A.comp (D.U 0 r).toLinearIsometry.toContinuousLinearMap)

theorem atReference_apply (x : E) :
    D.atReference r A x = D.U r 0 (A (D.U 0 r x)) := rfl

def lifted : Kin E →L[ℂ] Kin E :=
  D.frame.toLinearIsometry.toContinuousLinearMap.comp
    (((D.atReference r A).compLpL 2 volume).comp
      D.frame.symm.toLinearIsometry.toContinuousLinearMap)

theorem lifted_apply (x : Kin E) :
    D.lifted r A x = D.frame ((D.atReference r A).compLpL 2 volume (D.frame.symm x)) := rfl

theorem lifted_ae (x : Kin E) :
    ⇑(D.lifted r A x) =ᵐ[volume] fun s => D.U r s (A (D.U s r (x s))) := by
  rw [lifted_apply]
  filter_upwards [D.frame_ae ((D.atReference r A).compLpL 2 volume (D.frame.symm x)),
    (D.atReference r A).coeFn_compLpL (D.frame.symm x),D.back_ae x] with s h g k
  rw [h,g,k,atReference_apply,D.comp,D.comp]

theorem lifted_commutes (a : ℝ) (x : Kin E) :
    D.lifted r A (D.W a x) = D.W a (D.lifted r A x) := by
  apply Lp.ext
  filter_upwards [D.lifted_ae r A (D.W a x), D.W_ae a x, D.W_ae a (D.lifted r A x),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (D.lifted_ae r A x)]
    with s h g k j
  rw [h,g,k,j,D.comp,D.comp]

theorem lifted_mem (x : tests E) : D.lifted r A x.val ∈ tests E := by
  rw [lifted_apply]
  apply D.frame_mem
  rw [test_iff]
  exact ((D.atReference r A).integrable_comp (D.back_integrable x)).congr
    ((D.atReference r A).coeFn_compLpL (D.frame.symm x)).symm

def applyTest (x : tests E) : tests E := ⟨D.lifted r A x.val,D.lifted_mem r A x⟩

variable [CompleteSpace E]

theorem average_lifted (x : tests E) :
    D.average (D.applyTest r A x) = D.atReference r A (D.average x) := by
  change (∫ s : ℝ, D.frame.symm (D.lifted r A x.val) s) = _
  rw [lifted_apply,LinearIsometryEquiv.symm_apply_apply]
  exact (integral_congr_ae ((D.atReference r A).coeFn_compLpL (D.frame.symm x))).trans
    ((D.atReference r A).integral_comp_comm (D.back_integrable x))

theorem read_lifted (x : tests E) :
    D.read r (D.classOf (D.applyTest r A x)) = A (D.read r (D.classOf x)) := by
  rw [read_apply,coord_classOf,average_lifted,atReference_apply,D.comp,D.self,
    read_apply,coord_classOf]

def observable : D.Reduced →L[ℂ] D.Reduced :=
  (D.read r).symm.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp (D.read r).toLinearIsometry.toContinuousLinearMap)

theorem read_observable (z : D.Reduced) :
    D.read r (D.observable r A z) = A (D.read r z) :=
  (D.read r).apply_symm_apply _

theorem observable_descends (x : tests E) :
    D.observable r A (D.classOf x) = D.classOf (D.applyTest r A x) := by
  apply (D.read r).injective
  rw [read_observable,read_lifted]

theorem measured_average (x y : tests E) :
    (∫ a : ℝ, ⟪x.val,D.W a (D.lifted r A y.val)⟫_ℂ) =
      ⟪D.read r (D.classOf x),A (D.read r (D.classOf y))⟫_ℂ := by
  rw [← read_lifted,LinearIsometryEquiv.inner_map_map,averaged_inner]
  rfl

#print axioms lifted_ae
#print axioms lifted_commutes
#print axioms observable_descends
#print axioms measured_average
end ADM.Gowdy.History.Dynamics
