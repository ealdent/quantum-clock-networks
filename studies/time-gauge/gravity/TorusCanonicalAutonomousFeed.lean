import TorusCanonicalAutonomousLabel
import TorusCanonicalAutonomousGauge
/-! # One common uncorrelated input, including the entry transport -/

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


/-- Turn the old phase-dependent starting convention into a new blank tap.
On the forward leg we *apply* the actual chart evolution from base to origin. -/
def feed (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (base origin : Reading a) :
    (j : ℕ) → Bank (Logs R h j) ≃ₗᵢ[ℂ] Bank (Logs R h j)
  | 0 => (blankEquiv.symm.trans ((Causal.travel ρ w h β base origin).symm.trans blankEquiv))
  | _+1 => LinearIsometryEquiv.refl ℂ _

def cable (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (k : ℕ) (base origin : Reading a) :
    Wiring (cells R h k)
  | .inl (.inl i) => feed R h β base origin i.val
  | .inl (.inr _) => LinearIsometryEquiv.refl ℂ _
  | .inr _ => LinearIsometryEquiv.refl ℂ _

variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)

variable (base : Reading a)

theorem feed_at (origin : Reading a) (x : System) :
    (feed R h β base origin 0).symm (blankEquiv x) =
      blankEquiv (Successive.move ρ w h β base origin x) := rfl

/-- The routing tables below have no amplitudes or initial data as inputs. -/
def raster : Program (chip R h k) (Face (bits k) × Fin (bits k)) :=
  cube ((route R n q d y h β r t l v k g f).rewire
    (cable R h β k base (g 0))) (bits k)

def tracePath : Pathway (cells R h k) :=
  reroute (cable R h β k base (g 0)) (circuit R n q d y h β r t l v k g f)

theorem traced : Solves (raster R n q d y h β r t l v k g f base)
    (stages (tracePath R n q d y h β r t l v k g f base) (layer k) (bits k)) :=
  ((solved R n q d y h β r t l v k g f).rewire _).cube _ _

theorem trace_enter (x : Fock.Space) :
    tracePath R n q d y h β r t l v k g f base (.inl (.inl 0))
      (R.live h β (g 0) x) = blankEquiv (R.live h β base x) := by
  apply PiLp.ext
  intro i
  change Unit at i
  cases i
  change (Causal.travel ρ w h β base (g 0)).symm (Successive.seat R h β (g 0) x) =
    Successive.seat R h β base x
  apply (Causal.travel ρ w h β base (g 0)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Successive.move_seat R h β base (g 0) x).symm

theorem trace_end (x : System) (o : Reports R h k) :
    tracePath R n q d y h β r t l v k g f base (.inr ()) x o =
      guarded R n q d y h β r t l v k g f o x :=
  finalBank_at R n q d y h β r t l v k g f x o

#print axioms feed_at
#print axioms traced
#print axioms trace_enter
#print axioms trace_end

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
