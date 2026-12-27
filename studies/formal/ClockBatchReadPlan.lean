import Formal.ClockBatchReadGather

/-!
A layout carries a labelled real delay for each port. A Boolean decision law is realized on a layout if a single conserved binary effect has the prescribed conditional probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}
variable {P : Operator (I → X)} {Q R : Operator (J → X)}
open OddPath (Family table observe)
open ClockTrials (Law step report repeatAt)
variable {D E : Law Bool Bool} {u : Bool × ℝ}

structure Layout where
  Ports : Type
  finite : Fintype Ports
  date : Ports → ℝ

attribute [instance] Layout.finite

def size (l : Layout) := Fintype.card l.Ports
def empty : Layout := ⟨Empty,inferInstance,Empty.elim⟩
def prepend (u : Bool × ℝ) (l : Layout) : Layout :=
  ⟨Fin 3 ⊕ l.Ports,inferInstance,Sum.elim (OddProbe.slots u.2) l.date⟩

local instance : IsEmpty empty.Ports := inferInstanceAs (IsEmpty Empty)

theorem base : size empty = 0 := Fintype.card_eq_zero
theorem ports (u : Bool × ℝ) (l : Layout) : size (prepend u l) = 3 + size l := by
  change Fintype.card (Fin 3 ⊕ l.Ports) = _
  rw [Fintype.card_sum,Fintype.card_fin]
  rfl

def outcome (b : Bool) (p : ℝ) := if b then p else 1-p

local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def Ready (v : Family X) :=
  ∀ t, State (RayFrame.joint (fun i => v (OddProbe.slots t i)))

def Realizes (X : Type) [Fintype X] (l : Layout) (D : Law Bool Bool) :=
  ∃ M : Operator (l.Ports → X × X), Fits M ∧
    ∀ v : Family X, Ready v → ∀ b, outcome b (observe l.date M v) = D (table v) b

theorem identity (A : Mat X) : Commute A (mat 1) := by
  rw [mat,LinearMap.toMatrix'_one]
  exact Commute.one_right _

theorem constants (Y : Type) [Fintype Y] (I : Type) [Fintype I] :
    Fits (0 : Operator (I → Y)) ∧ Fits (1 : Operator (I → Y)) := by
  have z : Effect (0 : Operator (I → Y)) := by
    refine ⟨?_,?_,?_⟩
    · intro u v
      simp [dot]
    · intro u
      simp [mean,dot]
    intro u
    simpa [mean,dot] using weight_nn u
  have k : Effect (1 : Operator (I → Y)) := by simpa using Abstain.complement z
  exact ⟨⟨z,fun _ => by simp [mat]⟩,⟨k,fun _ => identity _⟩⟩

theorem terminal (X : Type) [Fintype X] (a : Bool) : Realizes X empty (report a) := by
  have e := constants (X × X) empty.Ports
  cases a
  · refine ⟨0,e.1,fun v _ b => ?_⟩
    cases b <;> simp [outcome,observe,RayFrame.read,probability,report]
  refine ⟨1,e.2,fun v _ b => ?_⟩
  have k : observe empty.date 1 v = 1 := by
    simp [observe,RayFrame.read,probability,Matrix.trace,Matrix.diag_apply,RayFrame.joint]
  rw [k]
  cases b <;> simp [outcome,report]

end ClockNetwork.BatchRead
