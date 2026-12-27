import Formal.ClockTwinMinimumContrast

/-!
A response may be any finite sum of continuous functions of readings from two banks. The functions and dates are fixed independently of the signs. No positivity or normalization is needed for the impossibility result.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}

structure Query (X Y : Type) where
  Left : Type
  Right : Type
  leftFinite : Fintype Left
  rightFinite : Fintype Right
  left : Left → ℝ
  right : Right → ℝ
  f : Response X Y Left Right
  continuous : Continuous f

attribute [instance] Query.leftFinite Query.rightFinite

def Query.cost (q : Query X Y) := Fintype.card q.Left + Fintype.card q.Right

def Query.works (q : Query X Y) (C : Model U) (x : X → ℂ) (B : Model V) (y : Y → ℂ) :=
  ShellSign.Detectable C x q.left (-q.left) ∧ ShellSign.Detectable B y q.right (-q.right)

def Query.payoff (q : Query X Y) (C : Model U) (x : X → ℂ) (B : Model V) (y : Y → ℂ)
    (t s : ℝ) (W : Mat (X × X)) (R : Mat (Y × Y)) :=
  contrast q.f (ShellSign.inputs C x q.left t W) (ShellSign.inputs C x (-q.left) t W)
    (ShellSign.inputs B y q.right s R) (ShellSign.inputs B y (-q.right) s R)

def rate (q : I → Query X Y) (C : Model U) (x : X → ℂ) (B : Model V) (y : Y → ℂ)
    (t s : ℝ) (W : Mat (X × X)) (R : Mat (Y × Y)) :=
  1/2 + (∑ i, (q i).payoff C x B y t s W R)/4

theorem obstruction (q : I → Query X Y)
    (C : Model U) (e : dot x x = 1) (B : Model V) (h : dot y y = 1)
    (n : ∀ i, ¬(q i).works C x B y) (t s : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
      rate q C x B y t s W R ≤ 1/2 := by
  let f := fun i => edge C x (q i).left B y (q i).right (q i).f
  have z (i : I) : Difference (f i) := by
    by_cases r : ShellSign.Detectable C x (q i).left (-(q i).left)
    · exact second C x _ B h _ (q i).continuous (fun u => n i ⟨r,u⟩)
    exact first C e _ B y _ (q i).continuous r
  obtain ⟨⟨u,v⟩,r⟩ := minimum _ z
  refine ⟨_,(allowed C t u).1,_,(allowed B s v).1,?_⟩
  simp only [rate,Query.payoff,visible]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg r (by norm_num))

theorem necessary (q : I → Query X Y)
    (C : Model U) (e : dot x x = 1) (B : Model V) (h : dot y y = 1) (t s : ℝ)
    (w : ∀ W, Allowed (UnitaryClock.total C) W → ∀ R, Allowed (UnitaryClock.total B) R →
      1/2 < rate q C x B y t s W R) : ∃ i, (q i).works C x B y := by
  by_contra! j
  obtain ⟨W,p,R,r,b⟩ := obstruction q C e B h j t s
  exact (w W p R r).not_ge b

end ClockNetwork.TwinMinimum
