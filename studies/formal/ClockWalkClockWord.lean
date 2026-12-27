import Formal.ClockWalkProbeUniversal

/-!
An event is reversible with the same operation in both directions. Cancel two consecutive occurrences of the same event, without assigning a coordinate or an orientation to the graph.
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

def toggle (i : E) : List E → List E
  | [] => [i]
  | j::l => if i=j then l else i::j::l

theorem stay (i : E) (h : Reduced u) : Reduced (toggle i u) := by
  cases u with
  | nil => exact .singleton _
  | cons j w =>
    by_cases b : i=j
    · rw [toggle,if_pos b]
      exact WalkProbe.tail h
    rw [toggle,if_neg b]
    exact List.isChain_cons_cons.mpr ⟨b,h⟩

theorem back (i : E) (h : Reduced u) : toggle i (toggle i u) = u := by
  cases u with
  | nil => simp [toggle]
  | cons j w =>
    by_cases b : i=j
    · subst j
      rw [toggle,if_pos rfl]
      cases w with
      | nil => rfl
      | cons k l => rw [toggle,if_neg (List.isChain_cons_cons.mp h).1]
    rw [toggle,if_neg b,toggle,if_pos rfl]

def reduce : List E → List E
  | [] => []
  | i :: w => toggle i (reduce w)

theorem clean (u : List E) : Reduced (reduce u) := by
  induction u with
  | nil => exact .nil
  | cons i w ih => exact stay i ih

theorem unchanged (h : Reduced u) : reduce u = u := by
  induction u with
  | nil => rfl
  | cons i w ih =>
    rw [reduce,ih (WalkProbe.tail h)]
    cases w with
    | nil => rfl
    | cons j w => rw [toggle,if_neg (List.isChain_cons_cons.mp h).1]

def read (F : E → D → D) (z : D) : List E → D
  | [] => z
  | i::w => F i (read F z w)

theorem pop (f : ∀ i, Function.Involutive (F i)) (i : E) (z : D) (u : List E) :
    read F z (toggle i u) = F i (read F z u) := by
  cases u with
  | nil => rfl
  | cons j w =>
    by_cases b : i=j
    · subst j
      rw [toggle,if_pos rfl,read,f i _]
    rw [toggle,if_neg b,read]

theorem action (f : ∀ i, Function.Involutive (F i)) (z : D) (u : List E) :
    read F z (reduce u) = read F z u := by
  induction u with
  | nil => rfl
  | cons i w ih => rw [reduce,pop f,ih,read]

end ClockNetwork.WalkClock
