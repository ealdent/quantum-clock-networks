import TorusCanonicalSuccessive
/-! # A finite first-crossing tree on the physical Hilbert space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

/-- At most n clock tapes. `none` records a stop at the current tick.
Depth zero is a timeout. Incompatible paths have zero Kraus map. -/
def Trail (α : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => α × Option (Trail α n)

instance trailFinite (α : Type) [Fintype α] : (n : ℕ) → Fintype (Trail α n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd α (Option (Trail α n)) _
      (@instFintypeOption (Trail α n) (trailFinite α n))

theorem sum_step {α B : Type} [Fintype α] [AddCommMonoid B]
    (F : Trail α (n+1) → B) :
    ∑ z, F z = ∑ i : α, (F (i,none) + ∑ z : Trail α n, F (i,some z)) := by
  change ∑ z : α × Option (Trail α n), F z = _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_option _

theorem sum_initial {α B : Type} [Fintype α] [AddCommMonoid B]
    (F : Trail α 0 → B) : ∑ z, F z = F () := by
  change ∑ z : Unit, F z = _
  simp

def mark {α : Type} : {n : ℕ} → Trail α n → ℕ
  | 0, _ => 0
  | _+1, (_,none) => 0
  | _+1, (_,some z) => mark z + 1

theorem mark_le {α : Type} (z : Trail α n) : mark z ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨i,_|z⟩ := z
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih z)

def tail (g : ℕ → Reading a) (j : ℕ) := g (j+1)

abbrev Logs (R : Protocol P L Y) (h : ℝ) (n : ℕ) := Trail (R.Tape h) n

def tape (R : Protocol P L Y) (h : ℝ) (i : R.Tape h) := Cascade.W (R.kraus h) i

theorem tape_complete (R : Protocol P L Y) (h : ℝ) : Complete (tape R h) :=
  Cascade.total (R.complete h) (R.steps h)

/-- The branching condition only reads the just-printed tape.
No time label from the grid enters the decision. -/
def monitor (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) :
    (n : ℕ) → (ℕ → Reading a) → Logs R h n → End
  | 0, _, _ => 1
  | _+1, _, (i,none) => if r.val ≤ L.display i then tape R h i else 0
  | n+1, g, (i,some z) => if r.val ≤ L.display i then 0 else
      monitor R h β r n (tail g) z * (Successive.move ρ w h β (g 0) (g 1) * tape R h i)

def amplitude (R : Protocol P L Y) (h : ℝ) (r : Reading a) :
    (n : ℕ) → (ℕ → Reading a) → Logs R h n → ℂ
  | 0, _, _ => 1
  | _+1, g, (i,none) => if r.val ≤ L.display i then amp R h (g 0) i else 0
  | n+1, g, (i,some z) => if r.val ≤ L.display i then 0 else
      amp R h (g 0) i * amplitude R h r n (tail g) z

def mass (R : Protocol P L Y) (h : ℝ) (r : Reading a) (n : ℕ)
    (g : ℕ → Reading a) (z : Logs R h n) := ‖amplitude R h r n g z‖ ^ 2

theorem mass_pos (R : Protocol P L Y) (h : ℝ) (r : Reading a) (n : ℕ)
    (g : ℕ → Reading a) (z : Logs R h n) : 0 ≤ mass R h r n g z := sq_nonneg _

#print axioms sum_step
#print axioms sum_initial
#print axioms mark_le
#print axioms tape_complete
#print axioms mass_pos

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
