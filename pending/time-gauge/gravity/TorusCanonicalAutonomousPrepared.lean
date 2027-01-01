import TorusCanonicalAutonomousSignals
import TorusCanonicalAutonomousSector
/-! # One physical preparation on the actual constrained Hilbert space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 2600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {radius τ : ℝ} (F : Plan P L d K radius τ) (ha : 0 < a)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a)
    {φ : Type} [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

open scoped Classical

def prepared : ↥(sectorSpace (commands F ha h β r t θ)) :=
  ⟨jointState F ha h β r t θ z x .stationary, jointState_zero F ha h β r t θ z x⟩

theorem prepared_unit (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖prepared F ha h β r t θ z x‖ = 1 :=
  jointState_unit F ha h β r t θ z x .stationary hz hx

theorem prepared_readout (j : Fin 3) (o : Ticket F.protocol h (ticks F.protocol h)) :
    let ξ := prepared F ha h β r t θ z x
    (⟪ξ,readout (commands F ha h β r t θ) (display F.protocol h (ticks F.protocol h)) (j,o) ξ⟫_ℂ).re =
      jointWeight F ha h β r t θ z x .stationary j o :=
  readout_equal _ _ _ _

def histogram (ξ : ↥(sectorSpace (commands F ha h β r t θ))) (j : Fin 3) (B : Set (Fin 2 × Fin 2)) :=
  ∑ o : Reports F.protocol h (ticks F.protocol h), if (o.1.2,o.2.2) ∈ B then
    (⟪ξ,readout (commands F ha h β r t θ) (display F.protocol h (ticks F.protocol h)) (j,some o) ξ⟫_ℂ).re else 0

theorem histogram_eq (j : Fin 3) (B : Set (Fin 2 × Fin 2)) :
    histogram F ha h β r t θ (prepared F ha h β r t θ z x) j B =
      jointProb F ha h β r t θ z x .stationary j B := by
  rw [histogram,jointProb]
  refine Finset.sum_congr rfl fun o _ => ?_
  split
  · exact prepared_readout F ha h β r t θ z x j (some o)
  rfl

#print axioms prepared_unit
#print axioms prepared_readout
#print axioms histogram_eq

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
