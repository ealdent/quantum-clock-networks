import TorusQuadraticPropagate
import TorusUnitaryInvariant

/-! # Exact oscillator dynamics on the translation-neutral Hilbert space. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (s c : ℝ) (A : Finset Site)

theorem propagate_neutral (r t : ℝ) {x : Space} (hx : x ∈ neutral) :
    propagate s c A r t x ∈ neutral := by
  let b := max |r| |t|
  have h := (cutoffLimit s c A b).tendsto x (le_max_left ..) (le_max_right ..)
  apply AntiWick.Infinite.neutral_closed.mem_of_tendsto h
  refine Eventually.of_forall fun N => ?_
  exact Path.evolve_mem (V:=neutral) (A:=corePath s c A N)
    (fun q _ hq => core_neutral s c A N q hq) 1 r t hx

def physicalU (r t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral where
  toLinearMap := ((propagate s c A r t).toLinearEquiv.toLinearMap.comp neutral.subtype).codRestrict
    neutral (fun x => propagate_neutral s c A r t x.property)
  invFun x := ⟨propagate s c A t r x.val,propagate_neutral s c A t r x.property⟩
  norm_map' x := (propagate s c A r t).norm_map x.val
  left_inv x := Subtype.ext ((propagate_comp s c A r t r x.val).trans (propagate_self ..))
  right_inv x := Subtype.ext ((propagate_comp s c A t r t x.val).trans (propagate_self ..))

theorem physicalU_apply (r t : ℝ) (x : ↥neutral) :
    (physicalU s c A r t x).val = propagate s c A r t x.val := rfl

theorem physicalU_comp (p r t : ℝ) (x : ↥neutral) :
    physicalU s c A r t (physicalU s c A p r x) = physicalU s c A p t x :=
  Subtype.ext (propagate_comp s c A p r t x.val)

theorem physicalU_joint (x : ↥neutral) :
    Continuous (fun p : ℝ × ℝ => physicalU s c A p.1 p.2 x) :=
  (propagate_joint s c A x.val).subtype_mk
    (fun p => propagate_neutral s c A p.1 p.2 x.property)

theorem physicalU_reverse (r t : ℝ) :
    (physicalU s c A r t).symm = physicalU s c A t r := LinearIsometryEquiv.ext fun _ => rfl
#print axioms propagate_neutral
#print axioms physicalU_apply
#print axioms physicalU_comp
#print axioms physicalU_joint
#print axioms physicalU_reverse

end ADM.Quantum.Osgood.Quadratic
