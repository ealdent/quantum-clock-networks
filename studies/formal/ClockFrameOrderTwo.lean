import Formal.ClockFrameOrderCriterion

/-!
The two signed-delay inputs share their first sample and their unknown basis. Though they are not literal reversals, their invariant contrast still vanishes at every origin.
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

open UnitaryAverage (pairs pair_group)

def twice (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :=
  shifted F A t ⊗ₖ shifted F A (t+s)

theorem lagged (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :
    twice F A (-s) t = changeBasis (evolution F (-s) ⊗ₖ evolution F (-s))
      (shifted F A (t+s) ⊗ₖ shifted F A t) := by
  rw [UnitaryAverage.tensor_change,moved,moved,Epoch.compose,Epoch.compose,
    add_neg_cancel_right,twice]

theorem hidden (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :
    0 ∈ mixes (pairs Z) (twice F A s t - twice F A (-s) t) := by
  apply UnitaryAverage.identify (pair_group Z) (fun _ _ => Commute.zero_right _)
  intro R h
  rw [lagged,mul_zero,Matrix.trace_zero,mul_sub,Matrix.trace_sub,
    UnitaryAverage.unchanged h (pair_group Z) ⟨_,unit F (-s),rfl⟩,twice,
    UnitaryAverage.agree h,sub_self]

def twoRate (T : Operator (Z × Z)) (F : Z → ℝ) (A : Mat Z) (s t : ℝ) (U : Mat Z) :=
  (probability T (changeBasis (U ⊗ₖ U) (twice F A s t)) + 1 -
    probability T (changeBasis (U ⊗ₖ U) (twice F A (-s) t)))/2

theorem two (F : Z → ℝ) (A : Mat Z) (s t : ℝ) (T : Operator (Z × Z)) :
    ∃ U : Mat Z, BasisChange U ∧ twoRate T F A s t U ≤ 1/2 := by
  obtain ⟨_,⟨U,u,rfl⟩,g⟩ := UnitaryAverage.actual (hidden F A s t)
    (UnitaryAverage.pair_compact Z) (pair_group Z) T
  have e : probability T 0 = 0 := by simp [probability]
  rw [UnitaryAverage.linear,e] at g
  exact ⟨U,u,by unfold twoRate;linarith⟩

theorem guess (F : Z → ℝ) (A U : Mat Z) (s t : ℝ) :
    twoRate (UnitaryAverage.blind (Z × Z)) F A s t U = 1/2 := by
  have e {X : Type} [Fintype X] (D : Mat X) : probability (UnitaryAverage.blind X) D = 0 := by
    rw [probability,UnitaryAverage.blind,op,LinearMap.toMatrix'_toLin',zero_mul,Matrix.trace_zero,
      Complex.zero_re]
  rw [twoRate,e,e,zero_add,sub_zero]

end ClockNetwork.FrameOrder
