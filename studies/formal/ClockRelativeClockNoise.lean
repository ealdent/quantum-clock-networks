import Formal.ClockRelativeClockLottery

/-!
A two-ticket wiring error is least favorable for a centered triple in the second bank. Its average score for every joint effect can be expressed before optimizing the measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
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
variable {T : Operator (Ports X × Ports Y)} {p q : Order}
variable {I : Type} [Fintype I] {δ ε : ℝ}

def bound (δ : ℝ) := min δ (1/2)

def unreliable (p : Order) (h : 0 ≤ δ) : Wiring Bool where
  weight i := if i then bound δ else 1-bound δ
  positive := by
    intro i
    cases i <;> simp only [bound,Bool.false_eq_true,↓reduceIte] <;> grind
  total := by simp
  first _ := p
  second i := if i then reverse p else p

theorem error (p : Order) (h : 0 ≤ δ) : (unreliable p h).error = bound δ := by
  have u : parity p ≠ -parity p := by unfold parity;split <;> norm_num
  simp [Wiring.error,unreliable,opposite,u]

theorem degrade (p : Order) (h : 0 ≤ δ) (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (b : ℝ) (s : ℝ) (R : Mat (Y × Y)) :
    average ((unreliable p h).rate T C x d (fun _ => t) (fun _ => W)
      B y (centered b) (fun _ => s) (fun _ => R)) =
    attenuate (bound δ) (average (success T C x d p t W B y (centered b) p s R)) := by
  have e := hidden T C x d p t W B y b p s R
  have a : ∀ f g : Bool → Bool → ℝ, ∀ z : ℝ,
      average (fun i j => z * f i j + (1-z) * g i j) = z * average f + (1-z) * average g :=
    by intros;unfold average;ring
  unfold Wiring.rate
  simp only [unreliable,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  rw [a,e,attenuate]
  ring

theorem worst (hδ : 0 ≤ δ) (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (b : ℝ) (m : Effect T)
    (p : Order) (t s : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
      average ((unreliable p hδ).rate T C x d (fun _ => t) (fun _ => W)
        B y (centered b) (fun _ => s) (fun _ => R)) ≤
      attenuate (bound δ) (value C x d B y (centered b)) := by
  obtain ⟨W,w,R,r,e⟩ := adverse C h d B g (centered b) m p p t s
  refine ⟨W,w,R,r,?_⟩
  rw [degrade,attenuate,attenuate]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right e _) (by
    unfold bound
    linarith [min_le_right δ (1/2:ℝ)])

end ClockNetwork.RelativeClock
