import TorusCanonicalSuccessiveInstrument
import TorusCanonicalSuccessiveBounds
/-! # A complete two-time measurement on one system -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

abbrev Port (R : Protocol P L Y) (h : ℝ) := R.Tape h × Fin 2
abbrev Record (R : Protocol P L Y) (h : ℝ) := Port R h × Port R h

def amp (R : Protocol P L Y) (h : ℝ) (r : Reading a) (i : R.Tape h) :=
  Cascade.amplitude (Spectrum.amplitude (L.expectation r)) i

theorem amp_sq (R : Protocol P L Y) (h : ℝ) (r : Reading a) (i : R.Tape h) :
    ‖amp R h r i‖^2 = R.law h r i := Cascade.amplitude_sq ..

/-- Print a fresh tape, then test a gravitational signal. -/
def stage (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h l : ℝ) (o : Port R h) : End :=
  fork (rotor P n q d y h l) o.2 * Cascade.W (R.kraus h) o.1

theorem stage_complete (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot)
    (y : X) (h l : ℝ) : Complete (stage R n q d y h l) := by
  have ht : Complete (fun i : R.Tape h => Cascade.W (R.kraus h) i) :=
    Cascade.total (R.complete h) (R.steps h)
  exact ht.thenDo (fork_complete (rotor_unitary P n q d y h l))

/-- The two scales supply the endpoints of a single evolution between stages.
The system is neither replaced nor returned to launch. -/
def process (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (o : Record R h) : End :=
  stage R n q d y h v o.2 * (move ρ w h β r t * stage R n q d y h l o.1)

theorem process_complete (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot)
    (y : X) (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) :
    Complete (process R n q d y h β r t l v) := by
  have hi : star (move ρ w h β r t) * move ρ w h β r t = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (move ρ w h β r t).norm_map_iff_adjoint_comp_self.mp (move_norm ρ w h β r t)
  have hm : Complete (fun i => move ρ w h β r t * stage R n q d y h l i) := by
    unfold Complete
    simp only [star_mul,mul_assoc]
    simp only [← mul_assoc (star (move ρ w h β r t)) (move ρ w h β r t),hi,one_mul]
    exact stage_complete ..
  exact hm.thenDo (stage_complete ..)

theorem process_povm (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot)
    (y : X) (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) :
    IsPOVM (fun i => outcome (process R n q d y h β r t l v)
      ((Fintype.equivFin (Record R h)).symm i)) :=
  (process_complete ..).valid

theorem loss_nonneg (R : Protocol P L Y) (h : ℝ) : 0 ≤ R.loss h := by
  have := displacement_pos (R.steps h)
  unfold Protocol.loss
  positivity

#print axioms amp_sq
#print axioms stage_complete
#print axioms process_complete
#print axioms process_povm
#print axioms loss_nonneg

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
