import Formal.ClockLampLimitPair
import Formal.ClockLampLimitBracket

/-!
Reading both parts. On every complete phase schedule the best
fair decoder has a computable score, with one common ceiling.
The same two inputs work for all these comparisons.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)
variable {α β : ℂ} (o : Setting α β)
open FiniteDial LampDecision
variable {a : ℝ} {A : Type} [Fintype A] (R : Rule levels a A)

def scores (p n : Results A) :=
  {v | ∃ d, admissible d ∧ LampDecision.score (LampDecision.joint p) (LampDecision.joint n) d = v}

def best (α β : ℂ) := 1/2 + advantage (restrict R) (amplitudes 1 1) (amplitudes α β)

include o in
theorem upper : best R α β ≤ 1/2+ceiling := by
  rw [best,← formula o]
  exact add_le_add le_rfl (limit _ _ _ (shifted o))

theorem optimal (p : Sharp P) (f : SymmetricOp F) :
    IsGreatest (scores (R.table e B P (twins D f s o).u)
      (R.table e B P (twins D f s o).v)) (best R α β) := by
  let W := twins D f s o
  refine decoder (restrict R) _ _ (R.row e B s p W.one) (R.row e B s p W.two) ?_
  intro i
  change diff (R.table e B P (Density.startWord D))
    (R.table e B P (Density.desired D α β)) i = _
  simp only [LampDecision.diff,Rule.table,Storage.choice,if_true,← mul_sub,← Density.aligned D,
    probability D B s p]
  rfl

theorem lamp_alone (f : SymmetricOp F) (j : ZMod 2) :
    (∑ i, R.table e B P (twins D f s o).u i j) =
    (∑ i, R.table e B P (twins D f s o).v i j) := by
  rw [Rule.column,Rule.column]
  exact ((twins D f s o).equal.local_eq B s).1 _

end ClockNetwork.LampLimit
