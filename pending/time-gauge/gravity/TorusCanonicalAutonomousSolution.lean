import TorusCanonicalAutonomousGraph
/-! # Unique physical history for each neutral input -/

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

def circuit : Pathway (cells R h k)
  | .inl (.inl i) => ink R h β r i.val g
  | .inl (.inr i) => pending R n q d y h β r t l k g f i.val
  | .inr _ => finalBank R n q d y h β r t l v k g f

theorem solved : Solves (program R n q d y h β r t l v k g f)
    (circuit R n q d y h β r t l v k g f) where
  onto := by
    intro z
    change Bank (Logs R h 0) at z
    refine ⟨z (),?_⟩
    change ink R h β r 0 g (z ()) = z
    apply PiLp.ext
    intro i
    change Unit at i
    cases i
    rfl
  next := by
    rintro ((i|i)|b) x
    · exact (advance_ink R h β r i.val g x).symm
    · exact (pending_succ R n q d y h β r t l k g f i.val x).symm
    · cases b
      · exact (pending_zero R n q d y h β r t l k g f x).symm
      · rfl

def hamiltonian : Register R h k →L[ℂ] Register R h k :=
  constraint (program R n q d y h β r t l v k g f)

def stationary : System →ₗᵢ[ℂ] Register R h k :=
  encode (program R n q d y h β r t l v k g f) (circuit R n q d y h β r t l v k g f)

theorem stationary_zero (x : System) :
    hamiltonian R n q d y h β r t l v k g f (stationary R n q d y h β r t l v k g f x) = 0 :=
  (solved R n q d y h β r t l v k g f).ground x

theorem exact_kernel (z : Register R h k) :
    hamiltonian R n q d y h β r t l v k g f z = 0 ↔
      ∃ x, stationary R n q d y h β r t l v k g f x = z :=
  (solved R n q d y h β r t l v k g f).kernel z

/-- The unscaled terminal vector is an amplitude in the unique stationary
solution, not an instruction supplied to the propagation constraint. -/
theorem stationary_end (x : System) (o : Reports R h k) :
    stationary R n q d y h β r t l v k g f x (.inr ()) o =
      factor (Step k) • guarded R n q d y h β r t l v k g f o x := by
  rw [← finalBank_at]
  rfl

#print axioms solved
#print axioms stationary_zero
#print axioms exact_kernel
#print axioms stationary_end

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
