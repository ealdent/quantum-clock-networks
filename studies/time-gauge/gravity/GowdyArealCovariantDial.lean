import GowdyArealCovariantChannels
import GowdyArealReadoutBase

/-! # Normalized time distribution with both momentum signs -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealReadout (position position_ae)
open ArealNested
variable [CompleteSpace E]

def dial (σ : Bool) : Packet E →L[ℂ] Packet E :=
  position.toLinearIsometry.toContinuousLinearMap.comp (channel σ)

theorem dial_ae (σ : Bool) (x : Packet E) :
    ⇑(dial σ x) =ᵐ[volume] fun l => display σ (mass l) (x l) := by
  refine (position_ae (channel σ x)).trans ?_
  filter_upwards [channel_ae σ x] with l hl
  rw [hl]
  rfl

theorem dial_inner (x y : Packet E) :
    ⟪dial true x,dial true y⟫_ℂ + ⟪dial false x,dial false y⟫_ℂ = ⟪x,y⟫_ℂ := by
  change ⟪position (channel true x),position (channel true y)⟫_ℂ +
    ⟪position (channel false x),position (channel false y)⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,channel_inner]

theorem dial_norm (x : Packet E) : ‖dial true x‖^2 + ‖dial false x‖^2 = ‖x‖^2 := by
  change ‖position (channel true x)‖^2 + ‖position (channel false x)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,channel_norm]

def probability (x : Packet E) : Measure ℝ := law (dial true x) + law (dial false x)

theorem probability_apply {S : Set ℝ} (hS : MeasurableSet S) (x : Packet E) :
    probability x S = ENNReal.ofReal
      (‖event hS (dial true x)‖^2 + ‖event hS (dial false x)‖^2) := by
  rw [probability,Measure.add_apply,law_apply hS,law_apply hS,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

theorem probability_unit {x : Packet E} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (probability x) := by
  constructor
  rw [probability_apply MeasurableSet.univ,event_univ,event_univ,dial_norm,hx]
  norm_num

#print axioms dial_ae
#print axioms dial_inner
#print axioms dial_norm
#print axioms probability_apply
#print axioms probability_unit

end ADM.Gowdy.ArealCovariant
