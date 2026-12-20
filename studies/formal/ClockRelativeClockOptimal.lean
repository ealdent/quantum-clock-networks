import Formal.ClockRelativeClockCompare

/-!
The equal-prior average supplies the upper bound for every layout of the two triples. No restriction on the joint effect is used. Known equal parity attains the same bound separately at all four orientations.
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

def success (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) (q : Order) (s : ℝ) (R : Mat (Y × Y))
    (a b : Bool) :=
  correct T (trial C x d p a t W) (trial B y l q b s R) a b

def average (f : Bool → Bool → ℝ) :=
  (f true true + f true false + f false true + f false false)/4

theorem shuffled (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) :
    bias C x (d ∘ p) = bias C x d := by
  have v : |parity p| = 1 := by unfold parity;split <;> norm_num
  have e : mark C x (d ∘ p) = parity p * mark C x d := shuffle (ShellSign.list C x d) p
  rw [bias,bias,e,abs_mul,v,one_mul]

theorem adverse (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) (m : Effect T)
    (p q : Order) (t s : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
      average (success T C x d p t W B y l q s R) ≤ value C x d B y l := by
  have w := UnitaryAverage.identity (X × X)
  have r := UnitaryAverage.identity (Y × Y)
  obtain ⟨_,⟨W,z,rfl⟩,_,⟨R,o,rfl⟩,e⟩ :=
    ParityRead.adverse (actions C) (compact C) (state C h _ t w) (state C h _ t w)
      (ceiling C h (d ∘ p) t) (actions B) (compact B) (state B g _ s r) (state B g _ s r)
      (ceiling B g (l ∘ q) s) m
  rw [ParityRead.contest,acted,acted,acted,acted,shuffled,shuffled] at e
  refine ⟨W,z,R,o,?_⟩
  simpa only [average,success,correct,trial,schedule,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,ParityRead.score,value] using e

theorem optimum (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) :
    (∃ T, fits T ∧ ∀ p q, parity p = parity q → ∀ t W, BasisChange W →
      ∀ s R, BasisChange R → ∀ a b,
        success T C x d p t W B y l q s R a b = value C x d B y l) ∧
    ∀ T, Effect T → ∀ p q t s,
      ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
        average (success T C x d p t W B y l q s R) ≤ value C x d B y l :=
  ⟨⟨_,conserved C x d B y l,fun p q z t _ w s _ r a b =>
      aligned C h d B g l p q z a b t s w r⟩,
    fun _ m => adverse C h d B g l m⟩

theorem criterion (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (B : Model V) (y : Y → ℂ) (l : Fin 3 → ℝ) :
    1/2 < value C x d B y l ↔ mark C x d ≠ 0 ∧ mark B y l ≠ 0 := by
  rw [value,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),lt_add_iff_pos_right,
    mul_pos_iff,or_iff_left (fun k => (gain_nonnegative C x d).not_gt k.1),
    gain_positive,gain_positive]

end ClockNetwork.RelativeClock
