import Formal.ClockWalkProbeResidue

/-!
Four Hermitian two-by-two matrices. Their normalized reflections require no choice of traversal direction. Their four off-diagonal entries occupy different nonzero residue classes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}

abbrev Bit := Fin 2
abbrev Letter := Fin 4
abbrev Qubit := Bit → ℂ

def color : Letter → ℂ := ![1,Complex.I,-1,-Complex.I]
def ink : Letter → ZMod 5 := ![1,2,-1,-2]

theorem color_rep (i : Letter) : Rep (color i) (ink i) := by
  have u : Rep 1 1 := by simpa using integer 1
  fin_cases i
  · exact u
  · exact imaginary
  · exact u.neg
  exact imaginary.neg

def back : Letter → ZMod 5 := ![1,-2,-1,2]

theorem back_rep (i : Letter) : Rep (conj (color i)) (back i) := by
  have u : Rep 1 1 := by simpa using integer 1
  fin_cases i <;> simp [color,back,Complex.conj_I]
  · exact u
  · exact imaginary.neg
  · exact u.neg
  exact imaginary

theorem different : Function.Injective ink := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by revert h; decide)

theorem ink_unit (i : Letter) : ink i * back i = 1 := by
  fin_cases i <;> decide

theorem color_unit (i : Letter) : color i * conj (color i) = 1 := by
  fin_cases i <;> simp [color,Complex.conj_I]

def raw (i : Letter) : Mat Bit := !![(2:ℂ),color i; conj (color i),-2]
def home : Qubit := ![1,0]

theorem raw_star (i : Letter) : (raw i)ᴴ = raw i := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [raw]

theorem raw_square (i : Letter) : raw i * raw i = (5:ℂ) • (1 : Mat Bit) := by
  rw [raw,Matrix.mul_fin_two]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [mul_comm (conj (color i)),
    color_unit] <;> ring

end ClockNetwork.WalkProbe
