import Formal.ClockReturnTwistIdentification

/-!
Move from H₀₁S† to S†H₀₁, keeping the actual start ket. At d=2 the Hadamard moves the initial ket, so a separate diagonal sign is necessary for this identification.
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

def balanced := 1 / Real.sqrt 2
def original (n : ℕ) := block n balanced * back n

theorem balance : 0 < balanced ∧ balanced^2 + balanced^2 = 1 := by
  unfold balanced
  constructor
  · positivity
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem block_unit (n : ℕ) : BasisChange (block n balanced) :=
  LateSign.unitary_gate (by simp) balance.2 (map_one _)

theorem back_unit (n : ℕ) : BasisChange (back n) :=
  UnitaryAverage.permutation (finRotate (n+2)).injective

theorem original_unit (n : ℕ) : BasisChange (original n) :=
  UnitaryAverage.compose (block_unit n) (back_unit n)

theorem phased_unit (n : ℕ) (h : Complex.normSq w = 1) : BasisChange (phased n balanced w) := by
  apply UnitaryAverage.compose (UnitaryAverage.compose (back_unit n) (block_unit n))
  apply diagonal_unit
  intro i
  rw [mark]
  split <;> simp [h]

theorem block_square (n : ℕ) : block n balanced * block n balanced = UnitaryAverage.eye (Index n) := by
  have u := block_unit n
  have h : (block n balanced)ᴴ = block n balanced := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp only [block,LateSign.gate,LateSign.mode]
    split_ifs <;> subst_vars <;>
      simp_all [LateSign.ket,@eq_comm (Index n)]
  rw [UnitaryAverage.BasisChange,h] at u
  exact u

theorem axis_fixed (p : 0 < n) : block n balanced *ᵥ ket (high n) = ket (high n) := by
  have h : high n ≠ 1 := by simp [high,Fin.ext_iff];omega
  have j : high n ≠ 0 := by simp [high,Fin.ext_iff]
  rw [block,LateSign.column,LateSign.mode,if_neg j,if_neg h]

end ClockNetwork.ReturnTwist
