import TorusCanonicalAutonomousHardware
import TorusCanonicalAutonomousPanel
/-! # An unobserved phase register in one stationary apparatus -/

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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {φ : Type} [Fintype φ]
variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (ha : 0 < a) (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

/-- All admissible entry phases in the register are installed simultaneously.
The coefficients z, outcome histories and input x are absent here. -/
def install (i : φ) :=
  archive R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k)

def state : Deck φ (Store R h k) :=
  cloud z (fun i => planted R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x)

theorem state_zero : machine (install R n q d y h β r t l v k ha θ) (state R n q d y h β r t l v k ha θ z x) = 0 := by
  exact cloud_zero z fun i => planted_zero R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x

theorem state_unit (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖state R n q d y h β r t l v k ha θ z x‖ = 1 :=
  cloud_unit hz fun _ => (LinearIsometry.norm_map _ _).trans hx

def seen (o : Ticket R h k) : ℝ :=
  let ξ := state R n q d y h β r t l v k ha θ z x
  (⟪ξ,record (install R n q d y h β r t l v k ha θ) (legend R h k) o ξ⟫_ℂ).re

theorem seen_blind (o : Ticket R h k) :
    let ξ := state R n q d y h β r t l v k ha θ z x
    seen R n q d y h β r t l v k ha θ z x o = (⟪ξ,screen φ (legend R h k) o ξ⟫_ℂ).re :=
  record_screen _ _ _ _ (state_zero R n q d y h β r t l v k ha θ z x)

theorem seen_complete (o : Reports R h k) :
    seen R n q d y h β r t l v k ha θ z x (some o) =
      success (Step k) (extra k) * ∑ i, ‖z i‖^2 * Trigger.weight
        R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o := by
  rw [seen_blind]
  dsimp only [screen,state]
  rw [cloud_ev,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posted_success]
  ring

theorem seen_busy (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    seen R n q d y h β r t l v k ha θ z x none = busy (Step k) (extra k) := by
  rw [seen_blind]
  dsimp only [screen,state]
  rw [cloud_ev]
  simp_rw [posted_busy,hx,one_pow,mul_one,←Finset.sum_mul,hz,one_mul]

#print axioms state_zero
#print axioms state_unit
#print axioms seen_blind
#print axioms seen_complete
#print axioms seen_busy

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
