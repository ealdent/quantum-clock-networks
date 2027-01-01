import SliceWeylBandDynamics

/-! # The commutator of neutral slab readings in the physical vacuum. -/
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

def twoPoint (p : Profile δ) (q : Profile ε) (x y t : ℝ) :=
  ⟪(actual p 0 x (encodeCore payloadGround)).val,
    (actual q t y (encodeCore payloadGround)).val⟫_ℂ

theorem twoPoint_eq (p : Profile δ) (q : Profile ε) (x y t : ℝ) :
    twoPoint p q x y t =
      ∑' m, atom p q 0 0 x y (fun k => (omega k + chargeCost k)*t) m := by
  rw [twoPoint,actual_apply,actual_apply,Fock.encodeCore_inner,moving_apply,moving_apply,
    neg_zero,step_zero,step_zero,step_ground,port_step,detector,detector,
    Fock.priced_two_point]
  simp only [atom,chargeCost,mul_neg,neg_neg]

theorem physical_im (p : Profile δ) (q : Profile ε) (x y t : ℝ) :
    (twoPoint p q x y t).im =
      gain (p.combine q) * costPulse (p.combine q) (x-y) t := by
  rw [twoPoint_eq,atom_total p q 0 0 x y (fun k => (omega k + chargeCost k)*t)
    (fun n => paidRate n*t) (by simp [mode_rate,mode_cost,paidRate]),
    Complex.im_ofReal_mul,ray_im _ (by simp [paid_neg])]
  rfl

def commutator (p : Profile δ) (q : Profile ε) (x y t : ℝ) :=
  ⟪(encodeCore payloadGround).val,
    (actual p 0 x (actual q t y (encodeCore payloadGround)) -
      actual q t y (actual p 0 x (encodeCore payloadGround))).val⟫_ℂ

theorem actual_sym (p : Profile δ) (t x : ℝ) (a b : ↥imageCore) :
    ⟪(actual p t x a).val,b.val⟫_ℂ = ⟪a.val,(actual p t x b).val⟫_ℂ := by
  obtain ⟨a,rfl⟩ := encodeCore.surjective a
  obtain ⟨b,rfl⟩ := encodeCore.surjective b
  rw [actual_apply,actual_apply,Fock.encodeCore_inner,Fock.encodeCore_inner,moving_sym]

theorem commutator_eq (p : Profile δ) (q : Profile ε) (x y t : ℝ) :
    (commutator p q x y t).im =
      2 * gain (p.combine q) * costPulse (p.combine q) (x-y) t := by
  rw [commutator,Submodule.coe_sub,inner_sub_right,← actual_sym p 0 x (encodeCore payloadGround),
    ← actual_sym q t y (encodeCore payloadGround),
    ← inner_conj_symm (𝕜:=ℂ) (x:=(actual q t y (encodeCore payloadGround)).val)]
  change (twoPoint p q x y t - conj (twoPoint p q x y t)).im = _
  rw [Complex.sub_im,Complex.conj_im,physical_im]
  ring
#print axioms twoPoint_eq
#print axioms physical_im
#print axioms actual_sym
#print axioms commutator_eq

end Tidal.Recoil

end ADM.Slice
