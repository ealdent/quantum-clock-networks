import GowdyArealCovariantClock
import GowdyArealCovariantPOVM
import GowdyArealReadoutPhase

/-! # The time effects descend to averaged histories and ignore scale phases -/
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

open Weyl (phase phase_norm)

theorem same_probability {x y : Packet E} {f : ℝ → ℂ} (hf : ∀ l, ‖f l‖ = 1)
    (hy : ⇑y =ᵐ[volume] fun l => f l • x l) :
    probability y = probability x := by
  have h (σ : Bool) : law (dial σ y) = law (dial σ x) := by
    refine ArealReadout.same_law (x := channel σ x) (y := channel σ y) hf ?_
    filter_upwards [channel_ae σ y,channel_ae σ x,hy] with l h₁ h₂ hl
    rw [h₁,h₂,hl,map_smul]
  rw [probability,probability,h true,h false]

theorem phase_insensitive (F : ArealSum.Family (Kin E)) (κ a b : ℝ) (x : Packet E) :
    probability ((twisted F κ).combine.U a b x) = probability (F.combine.U a b x) :=
  same_probability (f := fun l => phase (offset κ l a b))
    (fun l => phase_norm (offset κ l a b)) (twisted_ae F κ a b x)

theorem at_history {S : Set ℝ} (hS : MeasurableSet S) (D : Dynamics (Packet E))
    (a b : ℝ) (x : Packet E) :
    probability (D.U a b x) S = ENNReal.ofReal
      (⟪(D.read a).symm x,D.observable b (effect hS) ((D.read a).symm x)⟫_ℂ).re := by
  have h := D.read_transport a b ((D.read a).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [effect_born hS,←(D.read b).inner_map_map,D.read_observable,←h]

theorem at_log {S : Set ℝ} (hS : MeasurableSet S) (e : Sign) (a b : ℝ) (x : Full) :
    probability ((dynamics e).U a b x) S = ENNReal.ofReal
      (⟪(atLog e a).symm x,(dynamics e).observable b (effect hS) ((atLog e a).symm x)⟫_ℂ).re :=
  at_history hS (dynamics e) a b x

#print axioms same_probability
#print axioms phase_insensitive
#print axioms at_history
#print axioms at_log

end ADM.Gowdy.ArealCovariant
