import TorusCanonicalAutonomousCadence
import TorusCanonicalAutonomousReadout
/-! # Entry information that can be read back from the first stop -/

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


open scoped Classical

/-- Take every twenty-first position of the common timetable. -/
abbrev Address (k : ℕ) := Fin (k/70+1)
def spaced (k : ℕ) (j : Address k) : Preset k := ⟨21*j.val,by have := j.isLt; omega⟩
def distinguish (a : ℝ) (k : ℕ) (j : Address k) := preset a k (spaced k j)

private theorem stride (ha : 0 < a) (hk : 0 < k) (i j : Address k) (h : i < j) :
    4 * spacing a k < distinguish a k j - distinguish a k i := by
  have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have h₂ := tick_pos ha hk
  have ht : spacing a k = 5*tick a k := by unfold tick; ring
  unfold distinguish preset spaced
  dsimp only
  push_cast
  rw [ht]
  linarith [mul_le_mul_of_nonneg_left h₁ h₂.le]

theorem distinguished (ha : 0 < a) (hk : 0 < k) {i j : Address k} (hne : i ≠ j) :
    Disjoint (indices r k (distinguish a k i)) (indices r k (distinguish a k j)) := by
  apply indices_disjoint
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_sub_comm]
    exact (stride ha hk _ _ h).trans_le (le_abs_self _)
  exact (stride ha hk _ _ h).trans_le (le_abs_self _)

def identifies (R : Protocol P L Y) (h : ℝ) (r : Reading a) (k : ℕ)
    (j : Address k) (o : Reports R h k) : Prop :=
  mark o.1.1 ∈ indices r k (distinguish a k j)

theorem unique_address (ha : 0 < a) (hk : 0 < k) (i j : Address k) (o : Reports R h k)
    (hi : identifies R h r k i o) (hj : identifies R h r k j o) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (distinguished (r:=r) ha hk hn) hi hj

def codeword (k : ℕ) (j : Address k) (i : Preset k) : ℂ :=
  if i = spaced k j then 1 else 0

theorem codeword_mass (k : ℕ) (j : Address k) : ∑ i, ‖codeword k j i‖^2 = 1 := by
  rw [Finset.sum_eq_single (spaced k j)]
  · simp [codeword]
  · exact fun i _ h => by simp [codeword,h]
  simp

#print axioms distinguished
#print axioms unique_address
#print axioms codeword_mass

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
