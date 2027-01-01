import TorusCanonicalAutonomousGuarantee
/-! # Static or powered observation with the same record effects -/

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

/-- This index describes which state is presented to the same fixed
measurement. The apparatus receives no time as an argument. -/
inductive View where
  | stationary
  | running (τ : ℝ) (available : τ ∈ Set.Icc (π/4) (3*π/4))

def presented : View → Deck φ (Console R h k)
  | .stationary => quiet R n q d y h β r t l v k ha θ z x
  | .running τ _ => powered R n q d y h β r t l v k ha θ z x τ

theorem presented_shows (v₀ : View) : Shows R n q d y h β r t l v k ha θ z x
    (presented R n q d y h β r t l v k ha θ z x v₀) := by
  cases v₀ with
  | stationary => exact quiet_shows ..
  | running _ hτ => exact powered_shows R n q d y h β r t l v k ha θ z x hτ

theorem presented_norm (v₀ : View) (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖presented R n q d y h β r t l v k ha θ z x v₀‖ = 1 :=
  (presented_shows R n q d y h β r t l v k ha θ z x v₀).unit hz hx

theorem presented_loss (v₀ : View) (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    image R h k (presented R n q d y h β r t l v k ha θ z x v₀) none ≤ (27/32:ℝ)^(2*k+2) :=
  (((presented_shows R n q d y h β r t l v k ha θ z x v₀).erasure hz hx).1.2)

#print axioms presented_shows
#print axioms presented_norm
#print axioms presented_loss

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
