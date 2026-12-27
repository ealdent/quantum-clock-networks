import Formal.ClockFreeClockRoot

/-!
Products act in matrix order. These lemmas apply to any finite memory with unitary involutions, including settings that deliberately ignore some labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} [Fintype X] {M : E → Mat X} {T : V → Mat X}
variable {G : V → E → V → Prop}
open WalkClock


structure Controls (M : E → Mat X) : Prop where
  unitary : ∀ i, BasisChange (M i)
  twice : ∀ i, M i * M i = 1

def productOf (M : E → Mat X) (u : List E) : Mat X := (u.map M).prod

theorem nil (M : E → Mat X) : productOf M [] = 1 := rfl

theorem step (M : E → Mat X) (i : E) (u : List E) :
    productOf M (i::u) = M i * productOf M u := rfl

theorem append (M : E → Mat X) (u v : List E) :
    productOf M (u ++ v) = productOf M u * productOf M v := by
  simp [productOf]

theorem sends (h : Controls M) (u : List E) : BasisChange (productOf M u) := by
  induction u with
  | nil => exact UnitaryAverage.identity _
  | cons i v ih => exact UnitaryAverage.compose (h.unitary i) ih

theorem inverse {U : Mat X} (h : BasisChange U) : U * Uᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp h

theorem undo (h : Controls M) (i : E) :
    Function.Involutive (fun A : Mat X => M i * A) := by
  intro A
  dsimp only
  rw [← mul_assoc,h.twice,one_mul]

theorem collapse (h : Controls M) (u : List E) :
    productOf M (reduce u) = productOf M u := by
  have e (w : List E) : read (fun i A => M i * A) (1 : Mat X) w = productOf M w := by
    induction w with
    | nil => rfl
    | cons i w ih => exact congrArg (M i * ·) ih
  rw [← e,← e,action (undo h)]

theorem reversal (h : Controls M) (u : List E) :
    productOf M u.reverse = (productOf M u)ᴴ := by
  induction u with
  | nil => simp [nil]
  | cons i w ih =>
    have j : (M i)ᴴ = M i := by
      calc
        _ = (M i)ᴴ * (M i * M i) := by rw [h.twice,mul_one]
        _ = _ := by rw [← mul_assoc,show (M i)ᴴ * M i = 1 from h.unitary i,one_mul]
    rw [List.reverse_cons,append,ih,step,step,nil,mul_one,Matrix.conjTranspose_mul,j]

end ClockNetwork.FreeClock
