import Formal.ClockHiddenBitHalf

/-!
Identical statistics for all energy-conserving tests before marking
imply identical local states on both sides after marking. Neither
local test needs to conserve energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Stationary Witness
variable {E : I → ℝ} (B : Bands K E) {u v : X → ℂ}

theorem Same.bands (s : SymmetricOp K) (w : Same K u v) (i : I) :
    weight (B.part i u) = weight (B.part i v) := by
  have g := w _ (B.commute K s (Commute.refl _) i).symm
  have m (x : X → ℂ) : dot x (B.part i x) = (weight (B.part i x):ℂ) := by
    rw [← dot_self,← B.herm i,B.idem]
  rwa [m,m,Complex.ofReal_inj] at g

def LocalEquals (U V : X × I → ℂ) :=
  (∀ M : Operator X, mean (joined M 0) U = mean (joined M 0) V) ∧
  (∀ N : Operator I, mean (joined 0 N) U = mean (joined 0 N) V)

theorem Same.local_eq (s : SymmetricOp K) (w : Same K u v) :
    LocalEquals (mark B u) (mark B v) := by
  constructor
  · intro M
    rw [Stationary.discard,Stationary.discard,mean,mean,w _ (conserved B M s)]
  intro N
  rw [diagonal B s,diagonal B s]
  exact sum_congr rfl fun i _ => by rw [w.bands B s i]

theorem Twins.orthogonal (W : Twins F K P e) (p : SymmetricOp P) :
    dot W.u W.v = 0 := by
  rw [← W.yes,← p,W.no]
  simp [dot]

end ClockNetwork.HiddenBit
