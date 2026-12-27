import Formal.ClockReturnTwistOriginal

/-!
The pointed-coordinate comparison, including d = 2. It concerns the orbit in the multiplicative-domain calculation. The channel index is a different theorem.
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

def sign (i : Index 0) : ℂ := if i = 0 then -1 else 1

theorem rows (g : X → ℂ) (A : Mat X) (i j : X) :
    (diagonal g * A) i j = g i * A i j := by rw [diagonal,Matrix.diagonal_mul]

theorem cols (g : X → ℂ) (A : Mat X) (i j : X) :
    (A * diagonal g) i j = A i j * g j := by rw [diagonal,Matrix.mul_diagonal]

theorem binary_map :
    diagonal sign * original 0 = realStep 0 balanced * diagonal sign := by
  ext i j
  rw [rows,cols,original,realStep,
    Matrix.mul_apply,Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Index,Fin.sum_univ_two,sign,block,LateSign.gate,LateSign.mode,LateSign.ket,back,
      UnitaryAverage.relabel,show finRotate 2 0 = 1 by decide,show finRotate 2 1 = 0 by decide]

local instance (priority := 2000) (n : ℕ) : DecidableEq (Index n) :=
  fun i j => Classical.propDecidable (i=j)

theorem comparison (n : ℕ) :
    Equivalent (original n) (ket (high n)) (realStep n balanced) (ket (high n)) := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · have u : BasisChange (diagonal sign) := by
      apply diagonal_unit
      intro i
      rw [sign]
      split <;> simp
    refine ⟨_,_,u,finish rfl u,map_one _,?_,?_⟩
    · rw [diagonal_action,sign,if_neg (by simp [high]),one_smul]
    rw [one_smul,binary_map]
  have h := block_unit n
  refine ⟨_,_,h,finish rfl h,map_one _,axis_fixed p,?_⟩
  have q : block n balanced * block n balanced = 1 := block_square n
  rw [original,realStep,one_smul,← mul_assoc,q,one_mul,mul_assoc,q,mul_one]

end ClockNetwork.ReturnTwist
