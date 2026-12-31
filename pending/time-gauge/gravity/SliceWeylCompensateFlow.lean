import SliceWeylCompensateMap

/-! # The actual free group on the encoded subspace -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

open ContinuousLinearMap

abbrev plain : ↥Payload →ₗᵢ[ℂ] H := incl.comp keep

def costPhase (t : ℝ) (μ : Occ) := -(price μ * t)

def pricedIso (t : ℝ) : ↥Payload →ₗᵢ[ℂ] ↥Payload where
  toFun x := ⟨⟨Particles.rot (costPhase t) (plain x),
    rotation_mem (costPhase t) (keep x).property⟩,by
    intro μ hm
    change Particles.rot (costPhase t) (plain x) μ = 0
    rw [Particles.rot_apply,show plain x μ = 0 from payload_zero x hm,mul_zero]⟩
  map_add' x y := plain.injective (map_add (Particles.rot (costPhase t)) (plain x) (plain y))
  map_smul' c x := plain.injective (map_smul (Particles.rot (costPhase t)) c (plain x))
  norm_map' x := (Particles.rot (costPhase t)).norm_map (plain x)

def pricedFlow (t : ℝ) : Pair.Op ↥Payload := (pricedIso t).toContinuousLinearMap

theorem priced_coeff (t : ℝ) (v : ↥Payload) (μ : Occ) :
    incl (keep (pricedFlow t v)) μ = phase (-(price μ * t)) * incl (keep v) μ := rfl

theorem compensate_flow (t : ℝ) (v : ↥Payload) :
    compensate (pricedFlow t v) = flow t (compensate v) := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [flow_apply,evolution_coeff]
  by_cases h : μ ∈ range packOcc
  · obtain ⟨ν,rfl⟩ := h
    rw [packOcc,compensate_coeff _ ν.property,compensate_coeff _ ν.property,
      priced_coeff,dress_total]
  rw [compensate_zero _ h,compensate_zero _ h,mul_zero]

theorem physical_flow (t : ℝ) (v : ↥Payload) :
    (physical (pricedFlow t v)).val = toAmbient (flow t (compensate v)) := by
  rw [physical_apply,compensate_flow]

theorem priced_ground (t : ℝ) : pricedFlow t (port payloadGround) = port payloadGround := by
  apply compensate.injective
  rw [compensate_flow,compensate_ground,(ground_fixed t 0).1]

theorem priced_core (t : ℝ) (v : PCore) : pricedFlow t (port v) ∈ payloadCore :=
  (Particles.turn (costPhase t) (vector (inCore v))).property

#print axioms compensate_flow
#print axioms physical_flow
#print axioms priced_ground
#print axioms priced_core
end ADM.Slice.Tidal.Fock
