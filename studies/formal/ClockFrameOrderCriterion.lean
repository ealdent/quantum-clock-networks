import Formal.ClockFrameOrderRun

/-!
One fixed energy-conserving reader works for every origin and every frame. Conversely, for any reader and every origin there is a common frame attaining at most the stated success.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}
open ExchangeRead (shifted)
variable {t s : ℝ}

open CycleMaximum (contest)

def rate (T : Operator (Three Z)) (F : Z → ℝ) (A : Mat Z) (s t : ℝ) (U : Mat Z) :=
  contest T (run F A s t) (run F A (-s) t) U

theorem translate (T : Operator (Three Z)) (F : Z → ℝ) (A U : Mat Z) (s t : ℝ) :
    rate T F A s t U =
      contest T (start F A s) (start F A (-s)) (U * evolution F t) := by
  rw [rate,contest,sequence,sequence,contest]

theorem order (h : State A) (F : Z → ℝ) (s : ℝ) :
    (∃ T, Storage.Sharp T ∧
      (∀ H, Commute (Epoch.law (CycleProbe.total H)) (mat T)) ∧
      ∀ t U, BasisChange U → rate T F A s t U = success F A s) ∧
    ∀ T, Effect T → ∀ t, ∃ U, BasisChange U ∧ rate T F A s t U ≤ success F A s := by
  obtain ⟨⟨T,g,p,a⟩,b⟩ := at_zero h F s
  refine ⟨⟨T,g,p,fun t U u => ?_⟩,?_⟩
  · rw [translate]
    exact a _ (UnitaryAverage.compose u (unit F t))
  intro M m t
  obtain ⟨U,u,e⟩ := b M m
  refine ⟨U * (evolution F t).conjTranspose,UnitaryAverage.compose u
    (CycleMaximum.dual (unit F t)),?_⟩
  rw [translate,mul_assoc,show (evolution F t).conjTranspose * evolution F t = 1 from unit F t,
    mul_one]
  exact e

theorem criterion (h : State A) (F : Z → ℝ) (s : ℝ) :
    (∃ T, Effect T ∧ ∀ t U, BasisChange U → 1/2 < rate T F A s t U) ↔
      (mark F A s).im ≠ 0 := by
  obtain ⟨⟨T,p,_,a⟩,b⟩ := order h F s
  constructor
  · rintro ⟨M,g,k⟩ e
    obtain ⟨U,u,c⟩ := b M g 0
    rw [success,e,abs_zero,zero_div,add_zero] at c
    exact (k 0 U u).not_ge c
  intro e
  refine ⟨T,Storage.yes_effect p,fun t U u => ?_⟩
  rw [a t U u,success]
  exact lt_add_of_pos_right _ (div_pos (abs_pos.mpr e) (by positivity))

end ClockNetwork.FrameOrder
