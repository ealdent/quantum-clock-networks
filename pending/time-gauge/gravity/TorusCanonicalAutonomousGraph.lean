import TorusCanonicalAutonomousKernel
import TorusCanonicalAutonomousPost
/-! # A finite program carrying absolute scales and observer records -/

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


/-- Two groups of monitoring slots, one for each threshold, together
with a terminal register. The blank log is slot zero in each group. -/
abbrev Step (k : ℕ) := (Fin (k+1) ⊕ Fin (k+1)) ⊕ Unit
abbrev Instruction (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Bool

def cells (R : Protocol P L Y) (h : ℝ) (k : ℕ) : Step k → Type
  | .inl (.inl j) => Logs R h j.val
  | .inl (.inr j) => Report R h k × Logs R h j.val
  | .inr _ => Reports R h k

instance finite_cells (R : Protocol P L Y) (h : ℝ) (k : ℕ) :
    ∀ i, Fintype (cells R h k i)
  | .inl (.inl j) => inferInstanceAs (Fintype (Logs R h j.val))
  | .inl (.inr j) => inferInstanceAs (Fintype (Report R h k × Logs R h j.val))
  | .inr _ => inferInstanceAs (Fintype (Reports R h k))

abbrev Register (R : Protocol P L Y) (h : ℝ) (k : ℕ) := Book (cells R h k)

/-- Local instructions. The clock controls are inside `advance`, while
the true endpoints parameterize chart transport. Both binary forks are
switched by the retained logs. No product of sequential Kraus maps occurs
in this definition. -/
def link (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) : Instruction k → Link (cells R h k)
  | .inl (.inl i) => ⟨.inl (.inl i.castSucc),.inl (.inl i.succ),advance R h β r i.val g⟩
  | .inl (.inr i) => ⟨.inl (.inr i.castSucc),.inl (.inr i.succ),again R h β t k i.val f⟩
  | .inr false => ⟨.inl (.inl (Fin.last k)),.inl (.inr 0),start R n q d y h β t l k g f⟩
  | .inr true => ⟨.inl (.inr (Fin.last k)),.inr (),finish R n q d y h β v k f⟩

def program (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    Program (cells R h k) (Instruction k) where
  root := .inl (.inl 0)
  link := link R n q d y h β r t l v k g f
  reach := by
    intro p h₀ hs
    have left : ∀ i, p (.inl (.inl i)) :=
      Fin.induction h₀ (fun i => hs (.inl (.inl i)))
    have right : ∀ i, p (.inl (.inr i)) :=
      Fin.induction (hs (.inr false) (left (Fin.last k))) (fun i => hs (.inl (.inr i)))
    rintro ((i|i)|⟨⟩)
    · exact left i
    · exact right i
    · exact hs (.inr true) (right (Fin.last k))

theorem slots (k : ℕ) : Fintype.card (Step k) = 2*k+3 := by
  simp [Step,Fintype.card_sum]
  omega

#print axioms link
#print axioms program
#print axioms slots

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
