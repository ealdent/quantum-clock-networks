import Formal.ClockLastFormTwo

/-!
A scalar on the input to the return gate. This is the extra phase used in the clock deduction from a real shift and a balanced two-level reflection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

def diagonal (g : X → ℂ) := Matrix.diagonal g

theorem diagonal_unit {g : X → ℂ} (p : ∀ i, Complex.normSq (g i) = 1) :
    BasisChange (diagonal g) := by
  rw [UnitaryAverage.BasisChange,diagonal,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  have e : conj (g i) * g i = 1 := by simpa using LastWindow.cancel (p i) 1
  by_cases h : i=j
  · subst j
    simp [e]
  simp [h]

theorem diagonal_action (g : X → ℂ) (i : X) :
    diagonal g *ᵥ ket i = g i • ket i := by
  funext j
  by_cases h : i=j
  · subst j
    simp [diagonal,Matrix.mulVec,dotProduct,ket]
  simp [diagonal,Matrix.mulVec,dotProduct,ket,Ne.symm h]

def angle (n : ℕ) (q : ℂ) : Space n → ℂ
  | none => 1
  | some i => q^i.val

def atLast (n : ℕ) (w : ℂ) : Space n → ℂ
  | none => 1
  | some i => if i.val = n then w else 1

def twisted (n : ℕ) (a b : ℝ) (w : ℂ) := step n a b (-1) * diagonal (atLast n w)

theorem valid (n : ℕ) (h : a^2+b^2=1) (p : Complex.normSq w=1) :
    BasisChange (twisted n a b w) := by
  apply UnitaryAverage.compose (LateSign.valid _ h (by simp))
  apply diagonal_unit
  rintro (_|i)
  · exact map_one _
  simp only [atLast]
  split <;> simp [p]

theorem angles (n : ℕ) (p : Complex.normSq q=1) :
    BasisChange (diagonal (angle n q)) := by
  apply diagonal_unit
  rintro (_|i)
  · exact map_one _
  simp [angle,p]

end ClockNetwork.ReturnTwist
