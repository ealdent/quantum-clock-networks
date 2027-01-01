import TorusCanonicalAutonomousSolution
import TorusCanonicalAutonomousBorn
/-! # The actual two-trigger law as a physical record measurement -/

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


variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)

def read (o : Reports R h k) : Register R h k →L[ℂ] Register R h k :=
  effect (program R n q d y h β r t l v k g f) (.inr ()) o

theorem read_total : ∑ o, read R n q d y h β r t l v k g f o =
    sector (program R n q d y h β r t l v k g f) :=
  (solved R n q d y h β r t l v k g f).total (.inr ())

theorem read_self (o : Reports R h k) : IsSelfAdjoint (read R n q d y h β r t l v k g f o) :=
  effect_self (program R n q d y h β r t l v k g f) (.inr ()) o

theorem read_positive (o : Reports R h k) (z : Register R h k) :
    0 ≤ (⟪z,read R n q d y h β r t l v k g f o z⟫_ℂ).re :=
  effect_nonnegative (program R n q d y h β r t l v k g f) (.inr ()) o z

theorem read_commute (o : Reports R h k) :
    Commute (read R n q d y h β r t l v k g f o) (hamiltonian R n q d y h β r t l v k g f) :=
  effect_commute (program R n q d y h β r t l v k g f) (.inr ()) o

/-- Extracting a terminal component preserves the full unnormalized
branch state, including its phase and the effect of prior probes. -/
theorem read_branch (x : System) (o : Reports R h k) :
    portAmplitude (program R n q d y h β r t l v k g f) (.inr ()) o
      (stationary R n q d y h β r t l v k g f x) =
    guarded R n q d y h β r t l v k g f o x := by
  rw [stationary,amplitude_at,(solved R n q d y h β r t l v k g f).extract]
  exact finalBank_at R n q d y h β r t l v k g f x o

def prepare : Fock.Space →ₗᵢ[ℂ] Register R h k :=
  (stationary R n q d y h β r t l v k g f).comp (Successive.seat R h β (g 0))

theorem prepare_zero (x : Fock.Space) :
    hamiltonian R n q d y h β r t l v k g f (prepare R n q d y h β r t l v k g f x) = 0 :=
  stationary_zero R n q d y h β r t l v k g f _

theorem read_born (x : Fock.Space) (o : Reports R h k) :
    let z := prepare R n q d y h β r t l v k g f x
    (⟪z,read R n q d y h β r t l v k g f o z⟫_ℂ).re =
      Trigger.weight R n q d y h β r t l v k g f x o := by
  dsimp only [read]
  rw [effect_born,Trigger.weight,Successive.born]
  exact congrArg (fun z : System => ‖z‖^2)
    (read_branch R n q d y h β r t l v k g f (R.live h β (g 0) x) o)

#print axioms read_total
#print axioms read_self
#print axioms read_positive
#print axioms read_commute
#print axioms read_branch
#print axioms prepare_zero
#print axioms read_born

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
