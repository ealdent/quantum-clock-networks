import TorusCanonicalAutonomousLaunch
import TorusCanonicalAutonomousGroup
/-! # One Hamiltonian, with unknown entry phase entirely in the initial state -/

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
variable (u' : Face (bits k) → ℂ)

def baseline {a : ℝ} (ha : 0 < a) : Reading a :=
  ⟨-a/4, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The same chart state at all entries. The amplitudes of the phase
register do not appear in the installed Hamiltonian. -/
def input : Deck φ (Console R h k) :=
  cloud z fun _ => blank R h k (R.live h β (baseline ha) x)

def controller (i : φ) := raster R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha)

def assembled : Deck φ (Console R h k) :=
  cloud z fun i => compiled R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x u'

def quiet : Deck φ (Console R h k) :=
  assembled R n q d y h β r t l v k ha θ z x (fun _ => factor (Face (bits k)))

def powered (τ : ℝ) : Deck φ (Console R h k) :=
  bend (machine (controller R n q d y h β r t l v k ha θ)) (machine_self _) τ
    (input R h β k ha z x)

theorem powered_eq (τ : ℝ) :
    powered R n q d y h β r t l v k ha θ z x τ = assembled R n q d y h β r t l v k ha θ z x (programWave (bits k) τ) := by
  refine PiLp.ext fun i => ?_
  change bend (stack (fun j => constraint (controller R n q d y h β r t l v k ha θ j)))
      (stack_self (fun j => constraint_self (controller R n q d y h β r t l v k ha θ j))) τ (input R h β k ha z x) i = _
  rw [bend_at (fun j => constraint_self (controller R n q d y h β r t l v k ha θ j)),input,cloud_at,map_smul]
  exact congrArg ((z i) • ·) (compiled_run R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x τ)

theorem quiet_zero :
    machine (controller R n q d y h β r t l v k ha θ) (quiet R n q d y h β r t l v k ha θ z x) = 0 :=
  cloud_zero z fun i => compiled_stationary R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x

theorem quiet_invariant (τ : ℝ) :
    bend (machine (controller R n q d y h β r t l v k ha θ)) (machine_self _) τ
      (quiet R n q d y h β r t l v k ha θ z x) = quiet R n q d y h β r t l v k ha θ z x :=
  bend_fixed _ τ (quiet_zero R n q d y h β r t l v k ha θ z x)

theorem assembled_unit {p' : ℝ} (hu : Binomial u' p') (hz : ∑ i, ‖z i‖^2 = 1)
    (hx : ‖x‖ = 1) : ‖assembled R n q d y h β r t l v k ha θ z x u'‖ = 1 :=
  cloud_unit hz fun i => (compiled_norm R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x hu).trans hx

theorem powered_unit (τ : ℝ) (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖powered R n q d y h β r t l v k ha θ z x τ‖ = 1 := by
  rw [powered_eq]
  exact assembled_unit R n q d y h β r t l v k ha θ z x _ (wave_probability _ τ) hz hx

theorem quiet_unit (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖quiet R n q d y h β r t l v k ha θ z x‖ = 1 :=
  assembled_unit R n q d y h β r t l v k ha θ z x _ (uniform_mean _) hz hx

#print axioms powered_eq
#print axioms quiet_zero
#print axioms quiet_invariant
#print axioms assembled_unit
#print axioms powered_unit
#print axioms quiet_unit

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
