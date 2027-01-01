import TorusCanonicalSwitchInstrument
import TorusCanonicalSwitchReduced
/-! # The actual apparatus and gravitational interventions on the new view -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}

open ADM.Slice.Tidal
open Smear (Profile)
open Spectrum (ArrayClock Protocol)
open Fock.Lift (Reserve)
open Causal (Question)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {P : Apparatus ρ w D}
  {τ σ : ℝ} {p₀ : Profile τ} {b₀ : Slot} {L : ArrayClock p₀ b₀ s c a} {K : Set Fock.Space}

variable (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
  (h : ℝ) (β : ScaleTT.Frame) (t : Reading a)

def reindex (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) : Physical :=
  between (clockU (atPlanck β h) ρ w t.val) (clock β ρ w h t.val)

def loaded (x : Fock.Space) : (Pair.History.flow β ρ w h).Reduced :=
  Quotient.history β ρ w (fun k => R.input k x) h

theorem loaded_unit {x : Fock.Space} (hx : ‖x‖ = 1) : ‖loaded R h β x‖ = 1 := by
  unfold loaded Quotient.history
  rw [LinearIsometryEquiv.norm_map,R.input_norm,hx]

theorem reindex_live (x : Fock.Space) :
    reindex ρ w h β t (R.live h β t x) = switched β ρ w h t.val (loaded R h β x) := by
  change between (clockU (atPlanck β h) ρ w t.val) (clock β ρ w h t.val)
    (clockU (atPlanck β h) ρ w t.val (R.input h x)) = _
  rw [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    switched,view_apply,loaded,Quotient.history,LinearIsometryEquiv.apply_symm_apply]

theorem carried_kicks (P : Apparatus ρ w D) (Q : Question a) (i : Fin 2) :
    carry (reindex ρ w h β t) (Q.present P n p q b d h β t i) =
      Causal.effect
        (observe (between (clock β ρ w h t.val) (clockU (atPlanck β h) ρ w Q.r.val))
          (P.fixedKick n p b Q.y h Q.l).val)
        (observe (between (clock β ρ w h t.val) (clockU (atPlanck β h) ρ w Q.t.val))
          (P.fixedKick n q d Q.z h Q.j).val) Q.phase i := by
  change carry (between (clockU (atPlanck β h) ρ w t.val) (clock β ρ w h t.val))
    (carry (clockU (atPlanck β h) ρ w t.val)
      (Q.experiment P.measurement n n p q b d h β i)) = _
  rw [carry_comp,carry]
  simp only [Causal.Question.experiment,Causal.Question.first,Causal.Question.second,
    P.fire_eq,Causal.observe_effect,observe_trans,between]

theorem record_state (x : Fock.Space) (r : R.Tape h) :
    Cascade.W (fun i => carry (reindex ρ w h β t) (R.kraus h i)) r
      (switched β ρ w h t.val (loaded R h β x)) =
    reindex ρ w h β t (Cascade.W (R.kraus h) r (R.live h β t x)) := by
  rw [← reindex_live,carry_update]

#print axioms loaded_unit
#print axioms reindex_live
#print axioms carried_kicks
#print axioms record_state

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
