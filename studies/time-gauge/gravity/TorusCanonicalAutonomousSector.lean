import TorusCanonicalAutonomousMenu
/-! # The readout as a normalized POVM on the exact kernel -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 880000

variable {σ φ ι κ τ : Type} [Fintype σ] [Fintype φ] [Fintype ι] [Fintype κ]
  {A : ι → Type} [∀ i, Fintype (A i)]
variable (m : σ → φ → Program A κ) (label : ∀ j, A j → τ)
open scoped Classical

def sectorSpace := LinearMap.ker (rack m)

instance sectorSpace_complete : CompleteSpace ↥(sectorSpace m) := by
  exact @IsClosed.completeSpace_coe _ _ _ (sectorSpace m : Set (Deck σ (Panel φ A)))
    (ContinuousLinearMap.isClosed_ker (rack m))

def readout (p : σ × τ) : ↥(sectorSpace m) →L[ℂ] ↥(sectorSpace m) :=
  ((joint m label p).comp (sectorSpace m).subtypeL).codRestrict (sectorSpace m) (by
    intro x
    change rack m (joint m label p x.val) = 0
    have hx : rack m x.val = 0 := x.property
    exact (DFunLike.congr_fun (joint_commute m label p).eq.symm x.val).trans
      (by rw [ContinuousLinearMap.mul_apply,hx,map_zero]))

theorem readout_val (p : σ × τ) (x : ↥(sectorSpace m)) :
    (readout m label p x).val = joint m label p x.val := rfl

theorem readout_symmetric (p : σ × τ) (x y : ↥(sectorSpace m)) :
    ⟪readout m label p x,y⟫_ℂ = ⟪x,readout m label p y⟫_ℂ :=
  (joint_self m label p).isSymmetric x.val y.val

theorem readout_pos (p : σ × τ) (x : ↥(sectorSpace m)) :
    0 ≤ (⟪x,readout m label p x⟫_ℂ).re :=
  joint_positive _ _ _ _

theorem readout_total [Fintype τ] : ∑ p, readout m label p = 1 := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  rw [ContinuousLinearMap.sum_apply,Submodule.coe_sum]
  simp_rw [readout_val]
  rw [←ContinuousLinearMap.sum_apply]
  exact joint_total m label x.val x.property

theorem readout_equal (p : σ × τ) (x : ↥(sectorSpace m)) :
    (⟪x,readout m label p x⟫_ℂ).re = (⟪x.val,direct σ φ label p x.val⟫_ℂ).re :=
  joint_direct _ _ _ _ x.property

#print axioms sectorSpace_complete
#print axioms readout_val
#print axioms readout_symmetric
#print axioms readout_pos
#print axioms readout_total
#print axioms readout_equal

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
