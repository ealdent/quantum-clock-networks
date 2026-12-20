import Formal.ClockTwinCompassUniversal
import Formal.ClockSpreadPairQuarter

/-!
A universal ceiling for the comparison of two pure three-date clocks in independent hidden frames. Reduction to the trace of three rays also works for arbitrary dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinCompass
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)
variable {I : Type} [Fintype I] {δ ε : ℝ}
open RelativeClock (Order parity bias mark value trial schedule compare Ports correct success centered)
open OddFlip (clock qubit)
open scoped Real

theorem quarter (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ) :
    |mark C x d| ≤ 1/4 := by
  have v := ShellSign.prepared C h d
  rw [RelativeClock.mark,← OddScore.phase]
  exact SpreadPair.quarter (OddScore.available v 0) (OddScore.available v 1)
    (OddScore.available v 2)

theorem formula (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) :
    value C x d B y l = 1/2 + 2*|mark C x d| * |mark B y l|/3 := by
  rw [RelativeClock.value,RelativeClock.bias,RelativeClock.bias,div_mul_div_comm,
    ← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem bound (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) :
    value C x d B y l ≤ 13/24 := by
  rw [formula]
  have q := mul_le_mul (quarter C h d) (quarter B g l) (abs_nonneg _) (by norm_num)
  linarith only [q]

theorem worst (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ)
    {T : Operator (Ports X × Ports Y)} (m : Effect T)
    (p q : Order) (t s : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
      RelativeClock.average (success T C x d p t W B y l q s R) ≤ 13/24 := by
  obtain ⟨W,w,R,r,z⟩ := RelativeClock.adverse C h d B g l m p q t s
  exact ⟨W,w,R,r,z.trans (bound C h d B g l)⟩

end ClockNetwork.TwinCompass
