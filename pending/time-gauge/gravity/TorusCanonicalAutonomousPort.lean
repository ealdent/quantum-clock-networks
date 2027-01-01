import TorusCanonicalAutonomousAdvance
/-! # First passage controls a coherent binary probe on the retained system -/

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


/-- Both port amplitudes, followed by actual chart transport. -/
def port (P : Apparatus ρ w D) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l : ℝ) :
    System →ₗᵢ[ℂ] Bank (Fin 2) :=
  column (A:=fun i =>
      Successive.move ρ w h β r t * fork (Successive.rotor P n q d y h l) i) (by
    have he : ∀ A B : End, star (A * B) = star B * star A := fun A B => star_mul A B
    unfold Complete
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (fork_complete (rotor_unitary P n q d y h l))
    rw [he,mul_assoc,← mul_assoc (star (Successive.move ..)) (Successive.move ..),
      Trigger.transport,one_mul])

/-- A single switch controlled by the first accepted record, with zero
strength when the tape budget is exhausted. -/
def switch (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (k : ℕ) (g finish : ℕ → Reading a) (strength : ℕ → ℝ) :
    Bank (Logs R h k) →ₗᵢ[ℂ] Bank (Report R h k) :=
  append fun z => port P n q d y h β (g (mark z)) (finish (mark z)) (strength (mark z))

theorem switch_ink (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) (k : ℕ) (g finish : ℕ → Reading a)
    (strength : ℕ → ℝ) (u : System) (z : Report R h k) :
    switch R n q d y h β k g finish strength (ink R h β r k g u) z =
      Trigger.block R n q d y h β r (strength (mark z.1)) k g finish z u := rfl

/-- Generate fresh registers with blank second log, conditioned on the
retained first record. At depth zero `ink` acts as identity. -/
def start (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (l : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    Bank (Logs R h k) →ₗᵢ[ℂ] Bank (Report R h k × Logs R h 0) :=
  (append (fun o : Report R h k => ink R h β t 0 (f (mark o.1)))).comp
    (switch R n q d y h β k g (fun i => f i 0) (fun i => if i < k then l else 0))

/-- Second clock samples, indexed by the observed first stop. -/
def again (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (k j : ℕ) (f : ℕ → ℕ → Reading a) :
    Bank (Report R h k × Logs R h j) →ₗᵢ[ℂ] Bank (Report R h k × Logs R h (j+1)) :=
  controlled fun i => advance R h β t j (f (mark i.1))

/-- Suppress the last probe unless both searches succeeded. -/
def finish (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (v : ℝ) (k : ℕ) (f : ℕ → ℕ → Reading a) :
    Bank (Report R h k × Logs R h k) →ₗᵢ[ℂ] Bank (Reports R h k) :=
  controlled fun i => switch R n q d y h β k (f (mark i.1)) (fun _ => f k k)
    (fun j => if mark i.1 < k ∧ j < k then v else 0)

#print axioms port
#print axioms switch_ink
#print axioms start
#print axioms again
#print axioms finish

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
