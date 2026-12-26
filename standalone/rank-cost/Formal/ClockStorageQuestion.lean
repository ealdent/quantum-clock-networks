import Formal.ClockCompressedSix

/-!
A binary question is sharp if repeating its yes projection changes
nothing. Require an additive probability error on every input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection Witness
structure Sharp (P : Operator X) : Prop where
  herm : SymmetricOp P
  twice : ∀ u, P (P u) = P u

def accurate (P : Operator X) (r : Reference Y) (T : Operator (X × Y)) (ε : ℝ) :=
  ∀ u, |mean T (product u r.state) - mean P u| ≤ ε * weight u

def reads (H P : Operator X) (r : Reference Y) (ε : ℝ) :=
  ∃ T : Operator (X × Y), Effect T ∧ Commute (joined H r.law) T ∧ accurate P r T ε

theorem diff (x y : X → ℂ) :
    weight (x-y) = weight x - 2*(dot y x).re + weight y := by
  have e := congrArg Complex.re (dot_self (x-y))
  rw [dot_sub_r,dot_sub_l,dot_sub_l,dot_self,dot_self,← dual y x] at e
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at e
  linarith only [e]

namespace Sharp
variable {P : Operator X} (h : Sharp P) (u : X → ℂ)
include h
theorem form : dot u (P u) = (weight (P u):ℂ) := by
  rw [← dot_self,← h.herm,h.twice]

theorem probability : mean P u = weight (P u) := by rw [mean,h.form,Complex.ofReal_re]
theorem split : weight (P u) + weight (u-P u) = weight u := by
  rw [diff,← h.herm,h.form,Complex.ofReal_re]
  ring

theorem complement : mean P (u-P u) = 0 := by
  rw [mean,map_sub,h.twice,sub_self]
  simp [dot]
end Sharp

end ClockNetwork.Storage
