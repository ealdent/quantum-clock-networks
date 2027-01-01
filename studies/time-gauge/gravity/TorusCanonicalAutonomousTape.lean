import TorusCanonicalAutonomousBase
/-! # One coherent sampling step, with waiting branches and stored stops -/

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


/-- Append one tape only to a still active search. A positive threshold
test parks the amplitude at the stopping slot. A negative result writes the
tape and propagates to the next scale. Previously parked records pass unchanged. -/
def sample (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) :
    (j : ℕ) → (ℕ → Reading a) → (Logs R h j → System) → Logs R h (j+1) → System
  | 0,_,v,(i,none) => if r.val ≤ L.display i then tape R h i (v ()) else 0
  | 0,g,v,(i,some _) => if r.val ≤ L.display i then 0 else
      Successive.move ρ w h β (g 0) (g 1) (tape R h i (v ()))
  | _+1,_,v,(i,none) => v (i,none)
  | j+1,g,v,(i,some z) => sample R h β r j (tail g) (fun z => v (i,some z)) z

theorem sample_linear (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) (v w' : Logs R h j → System) (z : ℂ)
    (i : Logs R h (j+1)) :
    sample R h β r j g (fun i => v i + z • w' i) i =
      sample R h β r j g v i + z • sample R h β r j g w' i := by
  induction j generalizing g with
  | zero =>
    obtain ⟨i,_|i'⟩ := i <;> simp only [sample] <;> split <;> simp
  | succ j ih =>
    obtain ⟨i,_|i'⟩ := i
    · rfl
    exact ih (tail g) (fun a => v (i,some a)) (fun a => w' (i,some a)) i'

theorem sample_norm (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) (v : Logs R h j → System) :
    ∑ i, ‖sample R h β r j g v i‖^2 = ∑ i, ‖v i‖^2 := by
  induction j generalizing g with
  | zero =>
    rw [sum_initial,sum_step]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((tape_complete R h).iso (v ()))
    rw [sum_initial]
    simp only [sample]
    split <;> simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add,Successive.move_norm]
  | succ j ih =>
    rw [sum_step,sum_step (n:=j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sample]
    exact congrArg (_ + ·) (ih (tail g) (fun z => v (i,some z)))

def advance (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) : Bank (Logs R h j) →ₗᵢ[ℂ] Bank (Logs R h (j+1)) :=
  wire (sample R h β r j g) (sample_linear R h β r j g) (sample_norm R h β r j g)

theorem advance_apply (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) (v : Bank (Logs R h j)) (i : Logs R h (j+1)) :
    advance R h β r j g v i = sample R h β r j g v i := rfl

#print axioms sample_linear
#print axioms sample_norm
#print axioms advance_apply

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
