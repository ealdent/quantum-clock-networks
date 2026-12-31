import TorusCanonicalAutonomousPort
/-! # The terminal component is the observed two-trigger amplitude -/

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


/-- Layers during the second search. Each is indexed by the entire
first record and carries the unnormalized output of the first probe. -/
def pending (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (j : ℕ) :
    System →ₗᵢ[ℂ] Bank (Report R h k × Logs R h j) :=
  (append (fun i : Report R h k => ink R h β t j (f (mark i.1)))).comp
    ((switch R n q d y h β k g (fun i => f i 0) (fun i => if i < k then l else 0)).comp
      (ink R h β r k g))

theorem pending_zero (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (u : System) :
    start R n q d y h β t l k g f (ink R h β r k g u) =
      pending R n q d y h β r t l k g f 0 u := rfl

theorem pending_succ (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (j : ℕ) (u : System) :
    again R h β t k j f (pending R n q d y h β r t l k g f j u) =
      pending R n q d y h β r t l k g f (j+1) u := by
  let v := switch R n q d y h β k g (fun i => f i 0) (fun i => if i < k then l else 0)
    (ink R h β r k g u)
  apply PiLp.ext
  rintro ⟨i,o⟩
  exact congrArg (fun z : Bank (Logs R h (j+1)) => z o) (advance_ink R h β t j (f (mark i.1)) (v i))

def finalBank (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    System →ₗᵢ[ℂ] Bank (Reports R h k) :=
  (finish R n q d y h β v k f).comp (pending R n q d y h β r t l k g f k)

/-- The right hand side is the previously constructed, time-ordered
experiment. The left hand side uses only the coherent layer instructions. -/
theorem finalBank_at (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
    (u : System) (o : Reports R h k) :
    finalBank R n q d y h β r t l v k g f u o =
      guarded R n q d y h β r t l v k g f o u := by
  exact switch_ink R n q d y h β t k (f (mark o.1.1)) (fun _ => f k k)
    (fun j => if mark o.1.1 < k ∧ j < k then v else 0)
    (Trigger.block R n q d y h β r (if mark o.1.1 < k then l else 0) k g (fun i => f i 0) o.1 u) o.2

#print axioms pending_zero
#print axioms pending_succ
#print axioms finalBank_at

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
