import TorusCanonicalAutonomousComputer
/-! # One phase-independent and time-independent recording measurement -/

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

/-- Ordinary projective measurement on all hardware, with the same
measurement for a stationary preparation and for an autonomous run. -/
def image (ξ : Deck φ (Console R h k)) (o : Ticket R h k) : ℝ :=
  (⟪ξ,screen φ (display R h k) o ξ⟫_ℂ).re

theorem image_physical (o : Ticket R h k) :
    let ξ := quiet R n q d y h β r t l v k ha θ z x
    image R h k ξ o =
      (⟪ξ,record (controller R n q d y h β r t l v k ha θ) (display R h k) o ξ⟫_ℂ).re :=
  (record_screen _ _ _ _ (quiet_zero R n q d y h β r t l v k ha θ z x)).symm

theorem image_success (o : Reports R h k) :
    image R h k (assembled R n q d y h β r t l v k ha θ z x u') (some o) =
    finished (height k) u' * ∑ i, ‖z i‖^2 * Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o := by
  rw [image,screen,assembled,cloud_ev,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ := display_some R h k (tracePath R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha))
    (R.live h β (line ha (θ i) k 0) x) u' o
  dsimp only at h₀
  rw [compiled,h₀,trace_end,Trigger.weight,Successive.born]
  ring

theorem image_busy (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    image R h k (assembled R n q d y h β r t l v k ha θ z x u') none = working (height k) u' := by
  rw [image,screen,assembled,cloud_ev]
  have h₀ (i : φ) :
      (⟪compiled R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x u',
        mask (display R h k) none (compiled R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x u')⟫_ℂ).re =
      working (height k) u' := by
    refine (display_none R h k (tracePath R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha)) (R.live h β (line ha (θ i) k 0) x) u').trans ?_
    rw [R.live_norm,hx,one_pow,mul_one]
  simp_rw [h₀,←Finset.sum_mul,hz,one_mul]

def Shows (ξ : Deck φ (Console R h k)) : Prop :=
  ∃ u' : Face (bits k) → ℂ, ∃ p' ∈ Set.Icc (1/2:ℝ) 1,
    Binomial u' p' ∧ ξ = assembled R n q d y h β r t l v k ha θ z x u'

omit [Fintype φ] in
theorem quiet_shows : Shows R n q d y h β r t l v k ha θ z x (quiet R n q d y h β r t l v k ha θ z x) :=
  ⟨_,1/2,⟨le_rfl,by norm_num⟩,uniform_mean _,rfl⟩

theorem powered_shows {τ : ℝ} (hτ : τ ∈ Set.Icc (π/4) (3*π/4)) :
    Shows R n q d y h β r t l v k ha θ z x (powered R n q d y h β r t l v k ha θ z x τ) :=
  ⟨_,_,open_interval τ hτ,wave_probability _ τ,powered_eq R n q d y h β r t l v k ha θ z x τ⟩

#print axioms image_physical
#print axioms image_success
#print axioms image_busy
#print axioms quiet_shows
#print axioms powered_shows

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
