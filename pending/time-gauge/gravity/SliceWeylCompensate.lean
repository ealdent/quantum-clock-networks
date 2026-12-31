import SliceWeylCompensateEnergy
import SliceWeylCompensateVacuum

/-! # Neutral observables on the transported off-axis core -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 380000

open Quantum.AntiWick.Infinite (neutral)

/-- On the encoded domain the original finite-particle bound applies only to
payload quanta. The reference count can grow without bound. -/
def encoded : PCore →ₗᵢ[ℂ] ↥neutral := physical.comp port

def imageCore : Submodule ℂ ↥neutral := LinearMap.range encoded.toLinearMap

private theorem encoded_inj : Function.Injective encoded.toLinearMap := by
  intro x y h
  apply port.injective
  apply compensate.injective
  apply toAmbient.injective
  exact congrArg Subtype.val h

def encodeCore : PCore ≃ₗ[ℂ] ↥imageCore :=
  LinearEquiv.ofInjective encoded.toLinearMap encoded_inj

theorem encodeCore_val (x : PCore) : (encodeCore x).val = physical (port x) := rfl

theorem image_dense : closure (imageCore : Set ↥neutral) = range physical := by
  change closure (range (physical ∘ port)) = range physical
  rw [range_comp,physical.isometry.isClosedEmbedding.closure_image_eq,
    payload_dense.closure_range,image_univ]

theorem image_closed : IsClosed (range physical) :=
  physical.isometry.isClosedEmbedding.isClosed_range

theorem encoded_ground : (encodeCore payloadGround).val = Quantum.AntiWick.Infinite.vacuum :=
  physical_ground

theorem encoded_flow (t : ℝ) (x : PCore) :
    ∃ y : ↥imageCore, y.val.val = toAmbient (flow t (compensate (port x))) := by
  exact ⟨encodeCore ⟨pricedFlow t (port x),priced_core t x⟩,physical_flow t (port x)⟩

def transferred (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2)) (h0 : OffAxis a) :
    Module.End ℂ ↥imageCore := encodeCore.conj (payloadField a ha h0)

variable {a b : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : OffAxis a) (hb0 : OffAxis b)

theorem transferred_apply (x : PCore) :
    transferred a ha ha0 (encodeCore x) = encodeCore (payloadField a ha ha0 x) := by
  rw [transferred,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem encodeCore_inner (x y : PCore) :
    ⟪(encodeCore x).val,(encodeCore y).val⟫_ℂ = ⟪port x,port y⟫_ℂ :=
  LinearIsometry.inner_map_map (E:=↥Payload) (E':=↥neutral) (𝕜:=ℂ) physical _ _

theorem transferred_sym (x y : ↥imageCore) :
    ⟪(transferred a ha ha0 x).val,y.val⟫_ℂ =
    ⟪x.val,(transferred a ha ha0 y).val⟫_ℂ := by
  obtain ⟨x,rfl⟩ := encodeCore.surjective x
  obtain ⟨y,rfl⟩ := encodeCore.surjective y
  rw [transferred_apply,transferred_apply,encodeCore_inner,encodeCore_inner,payload_sym]

theorem transferred_comm {d : ℂ}
    (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d) (x : ↥imageCore) :
    transferred a ha ha0 (transferred b hb hb0 x) -
      transferred b hb hb0 (transferred a ha ha0 x) = d • x := by
  obtain ⟨x,rfl⟩ := encodeCore.surjective x
  simp only [transferred_apply]
  rw [← map_sub,payload_comm_apply ha hb ha0 hb0 hd,map_smul]

theorem transferred_two_point :
    ⟪(encodeCore payloadGround).val,
      (transferred a ha ha0 (transferred b hb hb0 (encodeCore payloadGround))).val⟫_ℂ =
      ∑' k, conj (a k) * b k := by
  rw [transferred_apply,transferred_apply,encodeCore_inner,payload_two_point]

#print axioms image_dense
#print axioms encoded_flow
#print axioms transferred_sym
#print axioms transferred_comm
#print axioms transferred_two_point
end ADM.Slice.Tidal.Fock
