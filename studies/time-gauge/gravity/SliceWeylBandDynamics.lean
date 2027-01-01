import SliceWeylBandSlope
import SliceWeylCompensate
import SliceStoneWeak

/-! # Heisenberg evolution on a neutral gravitational subspace. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open Fock (PCore port payloadGround pricedFlow priced_ground priced_core priced_law
  encodeCore imageCore)
set_option synthInstance.maxSize 4500
set_option synthInstance.maxHeartbeats 370000

/-- Evolve on the common domain with all reference energies included. -/
def step (t : ℝ) : Module.End ℂ PCore where
  toFun a := ⟨pricedFlow t (port a), priced_core t a⟩
  map_add' a b := by apply port.injective; change pricedFlow t (port (a+b)) = _; simp
  map_smul' c a := by apply port.injective; change pricedFlow t (port (c • a)) = _; simp

theorem port_step (t : ℝ) (a : PCore) :
    port (step t a) = pricedFlow t (port a) := rfl

theorem step_embedding (t : ℝ) (a : PCore) :
    (encodeCore (step t a)).val.val =
      Fock.toAmbient (Fock.flow t (Fock.compensate (port a))) :=
  Fock.physical_flow t (port a)

theorem step_ground (t : ℝ) : step t payloadGround = payloadGround :=
  port.injective (priced_ground t)

theorem step_zero (a : PCore) : step 0 a = a := by
  apply port.injective
  rw [port_step,priced_law.zero,ContinuousLinearMap.one_apply]

def moving (p : Profile δ) (t x : ℝ) : Module.End ℂ PCore :=
  step (-t) * detector p 0 x * step t

theorem moving_apply (p : Profile δ) (t x : ℝ) (a : PCore) :
    moving p t x a = step (-t) (detector p 0 x (step t a)) := rfl

theorem adjoint_step (t : ℝ) (a b : PCore) :
    ⟪port (step (-t) a), port b⟫_ℂ = ⟪port a,port (step t b)⟫_ℂ :=
  GroupLaw.reverse_inner priced_law t _ _

theorem detector_sym (p : Profile δ) (t x : ℝ) (a b : PCore) :
    ⟪port (detector p t x a),port b⟫_ℂ = ⟪port a,port (detector p t x b)⟫_ℂ :=
  Fock.payload_sym (slab_sum p t x) (slab_zero p t x) a b

theorem moving_sym (p : Profile δ) (t x : ℝ) (a b : PCore) :
    ⟪port (moving p t x a),port b⟫_ℂ = ⟪port a,port (moving p t x b)⟫_ℂ := by
  rw [moving_apply,moving_apply,adjoint_step,detector_sym,← adjoint_step (-t),neg_neg]

def actual (p : Profile δ) (t x : ℝ) := encodeCore.conj (moving p t x)

theorem actual_apply (p : Profile δ) (t x : ℝ) (a : PCore) :
    actual p t x (encodeCore a) = encodeCore (moving p t x a) := by
  rw [actual,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
#print axioms port_step
#print axioms step_embedding
#print axioms step_ground
#print axioms step_zero
#print axioms moving_apply
#print axioms adjoint_step
#print axioms detector_sym
#print axioms moving_sym
#print axioms actual_apply

end Tidal.Recoil

end ADM.Slice
