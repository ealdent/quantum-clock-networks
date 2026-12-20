import Formal.ClockReturnTwistCoordinates

/-!
Matrix action of W = S† H₀₁ on the numbered basis. The balanced block uses positive amplitude 1/√2. The input phase acts only at original coordinate 1.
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

def back (n : ℕ) := UnitaryAverage.relabel (finRotate (n+2))
def block (n : ℕ) (a : ℝ) := LateSign.gate (X:=Index n) 0 1 a a 1
def realStep (n : ℕ) (a : ℝ) := back n * block n a
def mark (n : ℕ) (w : ℂ) (i : Index n) := if i=1 then w else 1
def phased (n : ℕ) (a : ℝ) (w : ℂ) := realStep n a * diagonal (mark n w)

theorem backward (n : ℕ) (i : Index n) :
    back n *ᵥ ket i = ket ((finRotate (n+2)).symm i) :=
  LateSign.rotate (finRotate (n+2)).symm _

theorem wrap (n : ℕ) : back n *ᵥ ket 0 = ket (high n) := by
  rw [backward,show (finRotate (n+2)).symm 0 = high n from
    (Equiv.symm_apply_eq ..).mpr finRotate_last.symm]

theorem low (n : ℕ) : back n *ᵥ ket 1 = ket 0 := by
  rw [backward,show (finRotate (n+2)).symm 1 = 0 from (Equiv.symm_apply_eq ..).mpr (by simp)]

theorem outside (p : i < n) : descending n ⟨i,by omega⟩ ≠ 1 := by
  simp only [Ne,Fin.ext_iff,descending,Fin.val_one]
  omega

theorem advances (a : ℝ) (p : i < n) :
    realStep n a *ᵥ ket (descending n ⟨i,by omega⟩) = ket (descending n ⟨i+1,by omega⟩) := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,
    if_neg (positive _ _),if_neg (outside p),backward]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h : n+1-(i+1) < n+1 := by omega
  rw [descending,descending,finRotate_of_lt h]
  exact Fin.ext (by dsimp only;omega)

theorem return_one (n : ℕ) (a : ℝ) :
    realStep n a *ᵥ ket 1 = (a:ℂ) • ket (high n) - (a:ℂ) • ket 0 := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,
    if_neg (by simp),if_pos rfl,one_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_smul,wrap,low]

theorem return_zero (n : ℕ) (a : ℝ) :
    realStep n a *ᵥ ket 0 = (a:ℂ) • ket (high n) + (a:ℂ) • ket 0 := by
  rw [realStep,← Matrix.mulVec_mulVec,block,LateSign.column,LateSign.mode,if_pos rfl,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,wrap,low]

end ClockNetwork.ReturnTwist
