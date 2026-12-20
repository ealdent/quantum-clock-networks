import Formal.ClockWalkClockWord

/-!
Walks record traversed labels in reverse list order. An undirected network is represented by including both orientations. Only reachability from one anchor is needed for the consistency theorem.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}

def Undirected (G : V → E → V → Prop) := ∀ x i y, G x i y → G y i x

inductive Walk (G : V → E → V → Prop) (r : V) : V → List E → Prop where
  | start : Walk G r r []
  | step {x y i u} : Walk G r x u → G x i y → Walk G r y (i :: u)

def Connected (G : V → E → V → Prop) (r : V) := ∀ x, ∃ u, Walk G r x u

def Consistent (G : V → E → V → Prop) (r : V) :=
  ∀ ⦃x u v⦄, Walk G r x u → Walk G r x v → reduce u = reduce v

def Section (G : V → E → V → Prop) (F : E → D → D) (s : V → D) :=
  ∀ x i y, G x i y → s y = F i (s x)

def Fits (G : V → E → V → Prop) (r : V) (F : E → D → D) (z : D) :=
  ∃ s, s r = z ∧ Section G F s

def Free (G : V → E → V → Prop) (r : V) :=
  ∀ (D : Type) (F : E → D → D), (∀ i, Function.Involutive (F i)) → ∀ z, Fits G r F z

theorem follow {s : V → D} (h : Section G F s) (w : Walk G r x u) :
    s x = read F (s r) u := by
  induction w with
  | start => rfl
  | step _ j ih => rw [read,← ih,h _ _ _ j]

theorem chart (c : Connected G r) (h : Consistent G r) :
    ∃ L : V → List E, ∀ ⦃x u⦄, Walk G r x u → L x = reduce u := by
  choose v t using c
  exact ⟨fun x => reduce (v x),fun _ _ w => h (t _) w⟩

theorem sufficient (c : Connected G r) (h : Consistent G r) : Free G r := by
  obtain ⟨L,w⟩ := chart c h
  intro D F f z
  refine ⟨fun x => read F z (L x),?_,fun x i y g => ?_⟩
  · dsimp only
    rw [w .start,reduce,read]
  obtain ⟨u,p⟩ := c x
  dsimp only
  rw [w (p.step g),w p,reduce,pop f]

end ClockNetwork.WalkClock
