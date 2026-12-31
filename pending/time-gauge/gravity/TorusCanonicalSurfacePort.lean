import TorusCanonicalSurfacePair
import TorusCanonicalCausalPorts

/-! # A neutral binary graph instrument at finite resources -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open Pair.Sample (ev IsPOVM)
open ADM.Slice.Block (join)
variable (P : Apparatus ρ w D) (b : Trial) (n : ℕ) (h r : ℝ)

/-- One ordinary qubit controls the two orders of the same physical pulses.
Its second arm has phase +i before the final Hadamard. -/
def circuit : ADM.Slice.Pointer.Gate (ADM.Slice.Pointer.Ports ↥neutral) :=
  Causal.controlled (fire_unitary P b.detector n h r)
    (fire_unitary P b.standard n h b.strength) Complex.norm_I

def port (bit : Bool) : End :=
  Causal.arm (fire P b.detector n h r).val (fire P b.standard n h b.strength).val
    Complex.I (if bit then 1 else 0)

theorem circuit_apply (x : ↥neutral) :
    circuit P b n h r (join x 0) =
      join (port P b n h r false x) (port P b n h r true x) :=
  Causal.controlled_apply (fire_unitary P b.detector n h r)
    (fire_unitary P b.standard n h b.strength) Complex.norm_I x

theorem port_eq (bit : Bool) :
    port P b n h r bit =
      (1/2:ℂ) • ((fire P b.detector n h r).val * (fire P b.standard n h b.strength).val -
        arm bit • ((fire P b.standard n h b.strength).val * (fire P b.detector n h r).val)) := by
  cases bit
  · apply ContinuousLinearMap.ext
    intro x
    simp only [port,Bool.false_eq_true,↓reduceIte,arm,Causal.arm_zero,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,_root_.neg_smul,sub_neg_eq_add]
  · exact Causal.arm_one _ _ _

/-- Both outcomes are finite-mode operations, including their adjoints. -/
theorem port_mem (bit : Bool) : port P b n h r bit ∈ instruments := by
  rw [port_eq]
  exact instruments.smul_mem (instruments.sub_mem
    (instruments.mul_mem (fire P b.detector n h r).property
      (fire P b.standard n h b.strength).property)
    (instruments.smul_mem (instruments.mul_mem (fire P b.standard n h b.strength).property
      (fire P b.detector n h r).property) _)) _

/-- The two physical effects, in the order false, true. -/
def effect : Fin 2 → End :=
  Causal.effect (fire P b.detector n h r).val (fire P b.standard n h b.strength).val Complex.I

theorem povm : IsPOVM (effect P b n h r) :=
  Causal.order_povm (fire_unitary P b.detector n h r)
    (fire_unitary P b.standard n h b.strength) Complex.norm_I

theorem effect_mem (i : Fin 2) : effect P b n h r i ∈ instruments := by
  have hm (bit : Bool) : star (port P b n h r bit) * port P b n h r bit ∈ instruments :=
    instruments.mul_mem (instruments.star_mem' (port_mem P b n h r bit)) (port_mem P b n h r bit)
  fin_cases i
  · exact hm false
  · exact hm true

theorem born (x : ↥neutral) (bit : Bool) :
    ev x (effect P b n h r (if bit then 1 else 0)) = ‖port P b n h r bit x‖^2 :=
  Causal.born _ _ _ _ x

theorem complete (x : ↥neutral) :
    ‖port P b n h r false x‖^2 + ‖port P b n h r true x‖^2 = ‖x‖^2 := by
  have he := (povm P b n h r).total
  rw [Fin.sum_univ_two] at he
  rw [← born,← born,← map_add]
  exact (congrArg (ev x) he).trans (Pair.Sample.ev_one x)

#print axioms circuit_apply
#print axioms port_mem
#print axioms povm
#print axioms effect_mem
#print axioms complete
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
