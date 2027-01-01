import TorusCanonicalCausalClock
import TorusCanonicalStationaryEffects

/-! # Exact implementation by fixed kicks and the nonlinear propagator -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}

open TorusAtlas.Clip (continuum)

theorem observe_effect (W : Physical) (U V : End) (ζ : ℂ) (i : Fin 2) :
    observe W (effect U V ζ i) = effect (observe W U) (observe W V) ζ i := by
  have he : observe W (arm U V ζ i) = arm (observe W U) (observe W V) ζ i := by
    have sub (A B : End) : observe W (A-B) = observe W A - observe W B :=
      map_sub (relabel W) A B
    fin_cases i
    · simp only [Fin.zero_eta,arm_zero,observe_smul,observe_add,observe_mul]
    · change observe W (arm U V ζ 1) = arm (observe W U) (observe W V) ζ 1
      rw [arm_one,arm_one,observe_smul,sub,observe_mul,observe_smul,observe_mul]
  rw [effect,observe_mul,observe_star,he,effect]

/-- Evolution between two supplied log-scale offsets. Both directions are
available as unitary mathematical operations. -/
def travel (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) (β : ScaleTT.Frame)
    (r t : Reading a) : Physical :=
  (continuum (atPlanck β h) ρ w).evolve (TorusAtlas.Clip.rate (atPlanck β h) c)
    (s + r.val) (s + t.val)

theorem travel_eq (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) (β : ScaleTT.Frame)
    (r t : Reading a) :
    (clockU (atPlanck β h) ρ w r.val).symm.trans (clockU (atPlanck β h) ρ w t.val) =
      travel ρ w h β r t := by
  refine LinearIsometryEquiv.ext fun x => ?_
  unfold clockU travel
  rw [TorusUnitary.Path.evolve_symm,LinearIsometryEquiv.trans_apply,TorusUnitary.Path.cocycle]

namespace Question

variable (Q : Question a) (P : Apparatus ρ w D) (n : ℕ)
  (p : Profile δ) (q : Profile σ) (b d : Slot) (h : ℝ) (β : ScaleTT.Frame)

/-- Valid at every finite resolution, without matching or limiting assumptions. -/
theorem valid : IsPOVM (Q.experiment P.measurement n n p q b d h β) :=
  order_povm (P.fire_unitary n p b Q.y h β Q.r Q.l)
    (P.fire_unitary n q d Q.z h β Q.t Q.j) Q.unit

/-- The order question expressed on the slice at the supplied offset u₀. -/
def present (u₀ : Reading a) (i : Fin 2) : End :=
  observe (clockU (atPlanck β h) ρ w u₀.val).symm
    (Q.experiment P.measurement n n p q b d h β i)

theorem present_valid (u₀ : Reading a) : IsPOVM (Q.present P n p q b d h β u₀) :=
  Stationary.observe_povm _ (Q.valid P n p q b d h β)

theorem present_kicks (u₀ : Reading a) (i : Fin 2) :
    Q.present P n p q b d h β u₀ i =
      effect (observe (travel ρ w h β u₀ Q.r) (P.fixedKick n p b Q.y h Q.l).val)
        (observe (travel ρ w h β u₀ Q.t) (P.fixedKick n q d Q.z h Q.j).val) Q.phase i := by
  simp only [present,experiment,first,second,P.fire_eq,observe_effect,observe_trans,travel_eq]

theorem present_born (u₀ : Reading a) (x : ↥neutral) (i : Fin 2) :
    ev (clockU (atPlanck β h) ρ w u₀.val x) (Q.present P n p q b d h β u₀ i) =
      ev x (Q.experiment P.measurement n n p q b d h β i) := by
  rw [ev_eq,ev_eq,present,observe_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.inner_map_map]

end Question

#print axioms observe_effect
#print axioms travel_eq
#print axioms Question.valid
#print axioms Question.present_valid
#print axioms Question.present_kicks
#print axioms Question.present_born

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
