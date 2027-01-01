import TorusCanonicalShearGateDelay

/-! # A qubit comparison with a moving test and a fixed reference -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}


structure Compares (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p T : ℝ) (A B : Wire) (b : ℝ → Surface.Trial) (r : ℝ → ℝ) : Prop where
  test : Realizes J R a ρ j p T A (fun t => (b t).detector.ideal (r t))
  ref : Realizes J R a ρ j p T B (fun t => (b t).standard.ideal (b t).strength)

theorem Response.time (f : Response J R a ρ j p T Y d) (hm : Tendsto M atTop atTop)
    (b : Surface.Trial) (l r : ℝ) :
    Compares J R a ρ j p T (ShearGate.delayedTrial J R M Y b l r) (reference J R b)
      (fun t => Regraph.move b (l*d t)) (fun _ => r) :=
  ⟨f.delayedTrial hm b l r,reference_realizes b⟩

theorem Response.strength (f : Response J R a ρ j p T Y d) (b : Surface.Trial) (l : ℝ) :
    Compares J R a ρ j p T (ShearGate.ray J R Y b.detector l) (reference J R b)
      (fun _ => b) (fun t => l*d t) :=
  ⟨f.ray b.detector l,reference_realizes b⟩

theorem Response.both (f : Response J R a ρ j p T Y d) (g : Response J R a ρ j p T Z e)
    (hm : Tendsto M atTop atTop) (b : Surface.Trial) (l m : ℝ) :
    Compares J R a ρ j p T (ShearGate.delayed J R M Y Z b.detector l m) (reference J R b)
      (fun t => Regraph.move b (l*d t)) (fun t => m*e t) := by
  refine ⟨?_,reference_realizes b⟩
  simp only [Regraph.detector]
  exact f.delayed g hm b.detector l m

def output (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ) (bit : Bool) : End :=
  Causal.arm (A n L h t) (B n L h t) Complex.I (if bit then 1 else 0)

def question (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ) :=
  Causal.effect (A n L h t) (B n L h t) Complex.I

theorem output_eq (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ) (bit : Bool) :
    output A B n L h t bit = (1/2:ℂ) • (A n L h t * B n L h t -
      ADM.Slice.GraphFlux.arm bit • (B n L h t * A n L h t)) := by
  cases bit
  · apply ContinuousLinearMap.ext
    intro x
    simp [output,ADM.Slice.GraphFlux.arm,Causal.arm_zero,sub_eq_add_neg]
  · exact Causal.arm_one _ _ _

theorem Compares.povm (f : Compares J R a ρ j p T A B b r)
    (n : ℕ) (L : Marks) (h t : ℝ) : IsPOVM (question A B n L h t) :=
  order_povm (f.test.gate n L h t) (f.ref.gate n L h t) Complex.norm_I

theorem Compares.circuit (f : Compares J R a ρ j p T A B b r)
    (n : ℕ) (L : Marks) (h t : ℝ) (x : ↥neutral) :
    Causal.controlled (f.test.gate n L h t) (f.ref.gate n L h t) Complex.norm_I
      (ADM.Slice.Block.join x 0) = ADM.Slice.Block.join
        (output A B n L h t false x) (output A B n L h t true x) :=
  Causal.controlled_apply _ _ _ _

theorem born_question (A B : Wire) (n : ℕ) (L : Marks) (h t : ℝ)
    (bit : Bool) (x : ↥neutral) :
    ev x (question A B n L h t (if bit then 1 else 0)) = ‖output A B n L h t bit x‖^2 :=
  Causal.born _ _ _ _ _

#print axioms Compares.povm
#print axioms Compares.circuit
#print axioms Response.time
#print axioms Response.strength
#print axioms Response.both
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
