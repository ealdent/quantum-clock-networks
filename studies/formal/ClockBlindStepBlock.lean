import Formal.ClockBlindStepReorder

/-!
The four labels zero, one, two, one can supply two disjoint one-step comparisons or one two-step comparison. One binary detector may mix the two uses.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

local instance (priority := 2000) : DecidableEq (Fin 2 ⊕ I) :=
  fun x y => Classical.propDecidable (x=y)
local instance (priority := 2000) : DecidableEq (Fin 2 ⊕ Fin 2 ⊕ I) :=
  fun x y => Classical.propDecidable (x=y)

def block (d : I → Fin 3) := put 0 1 (put 2 1 d)

def wire (I : Type) : Equiv.Perm (Fin 2 ⊕ Fin 2 ⊕ I) :=
  Equiv.swap (Sum.inl 1) (Sum.inr (Sum.inl 0))

omit [Fintype I] in
theorem labels (d : I → Fin 3) : block d ∘ wire I = put 0 2 (put 1 1 d) := by
  funext x
  cases x with
  | inl i => fin_cases i <;> simp [wire,Equiv.swap_apply_def,block,put,pair]
  | inr x =>
    cases x with
    | inl j => fin_cases j <;> simp [wire,Equiv.swap_apply_def,block,put,pair]
    | inr i => simp [wire,Equiv.swap_apply_def,block,put]

theorem near (h : Signal d f) :
    Signal (block d) (fun t p => rate 0 1 t p * f t p) := (h.skip 2 1).use 0 1

theorem both (h : Signal d f) :
    Signal (block d) (fun t p => rate 0 1 t p * (rate 2 1 t p * f t p)) := (h.use 2 1).use 0 1

theorem far (h : Signal d f) :
    Signal (block d) (fun t p => rate 0 2 t p * f t p) := by
  apply Signal.reorder (wire I)
  rw [labels]
  exact (h.skip 1 1).use 0 2

end ClockNetwork.BlindStep
