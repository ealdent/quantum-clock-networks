import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- A two-level clock and a two-level system. Index 0 is 00, 1 is 01,
   2 is 10 and 3 is 11, clock first. The constraint has clock energies
   0, 1 and system energies 0, -1, so that 00 and 11 are the physical
   vectors. No dial is given in this file. -/
namespace Commutant
open Matrix

variable {n R : Type*} [Fintype n] [CommRing R]

/-- A change of description that commutes with the constraint keeps
    every physical vector physical. -/
theorem stays (H W : Matrix n n R) (comm : H * W = W * H) (v : n → R) (phys : H *ᵥ v = 0) :
    H *ᵥ (W *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, comm, ← Matrix.mulVec_mulVec, phys, Matrix.mulVec_zero]

/-- Constraint: clock energy plus system energy, no interaction. -/
def H : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

/-- Rotation inside the physical space, identity elsewhere. -/
def W : Matrix (Fin 4) (Fin 4) ℚ :=
  !![3/5, 0, 0, 4/5; 0, 1, 0, 0; 0, 0, 1, 0; -4/5, 0, 0, 3/5]

/-- A stationary vector in which the system oscillates relative to the
    clock with visibility 24/25. -/
def moving : Fin 4 → ℚ := ![3/5, 0, 0, 4/5]

/-- A product vector in which nothing changes. -/
def still : Fin 4 → ℚ := ![1, 0, 0, 0]

theorem commutes : H * W = W * H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, W, Matrix.mul_apply, Fin.sum_univ_four]

theorem orthogonal : Wᵀ * W = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> norm_num

theorem physical : H *ᵥ moving = 0 := by
  ext i
  fin_cases i <;> simp [H, moving, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Same constraint, same stationary vector, nothing happens.** The
    change of description commutes with the constraint and turns the
    oscillating vector into the still one. -/
theorem freezes : W *ᵥ moving = still := by
  ext i
  fin_cases i <;> simp [W, moving, still, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- A matrix that acts separately on clock and system. -/
def local_ (u v : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![u 0 0 * v 0 0, u 0 0 * v 0 1, u 0 1 * v 0 0, u 0 1 * v 0 1;
     u 0 0 * v 1 0, u 0 0 * v 1 1, u 0 1 * v 1 0, u 0 1 * v 1 1;
     u 1 0 * v 0 0, u 1 0 * v 0 1, u 1 1 * v 0 0, u 1 1 * v 0 1;
     u 1 0 * v 1 0, u 1 0 * v 1 1, u 1 1 * v 1 0, u 1 1 * v 1 1]

/-- The change of description is not a separate change of the clock and
    of the system. It moves the boundary between them. -/
theorem not_local : ¬ ∃ u v : Matrix (Fin 2) (Fin 2) ℚ, W = local_ u v := by
  rintro ⟨u, v, e⟩
  have a := congrFun (congrFun e 0) 0
  have b := congrFun (congrFun e 3) 0
  have c := congrFun (congrFun e 1) 0
  simp [W, local_] at a b c
  rcases c with c | c
  · rw [c, zero_mul] at a
    norm_num at a
  · rw [c, mul_zero] at b
    norm_num at b

#print axioms stays
#print axioms commutes
#print axioms orthogonal
#print axioms physical
#print axioms freezes
#print axioms not_local
end Commutant
