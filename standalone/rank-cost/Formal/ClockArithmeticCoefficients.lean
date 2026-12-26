import Formal.ClockArithmeticRelations

/-!
The last coefficient in each difference block cancels its sum.
The first block consists of the three individual roots.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum Storage

def coeff0 (z : Fin 18 → ℤ) : Fin 3 → ℤ :=
  ![z 0,z 1,z 2]

def coeff1 (z : Fin 18 → ℤ) : Fin 3 → ℤ :=
  ![z 3,z 4,-(z 3+z 4)]

def coeff2 (z : Fin 18 → ℤ) : Fin 5 → ℤ :=
  ![z 5,z 6,z 7,z 8,-(z 5+z 6+z 7+z 8)]

def coeff3 (z : Fin 18 → ℤ) : Fin 5 → ℤ :=
  ![z 9,z 10,z 11,z 12,-(z 9+z 10+z 11+z 12)]

def coeff4 (z : Fin 18 → ℤ) : Fin 4 → ℤ :=
  ![z 13,z 14,z 15,-(z 13+z 14+z 15)]

def coeff5 (z : Fin 18 → ℤ) : Fin 3 → ℤ :=
  ![z 16,z 17,-(z 16+z 17)]

set_option maxHeartbeats 1300000 in
theorem expand (z : Fin 18 → ℤ) (e : ∑ j, (z j:ℝ) * gaps j = 0) :
    relation (coeff0 z) (coeff1 z) (coeff2 z) (coeff3 z) (coeff4 z) (coeff5 z) 0 := by
  simp only [relation,blend,coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,
    idx0,idx1,idx2,idx3,idx4,idx5,Compressed.row0,Compressed.row1,
    Compressed.row2,Compressed.row3,Compressed.row4,Compressed.row5,
    levels,Function.comp_apply,gaps,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_succ,Matrix.cons_val_zero] at e ⊢
  push_cast
  linear_combination (norm := ring!) e

end ClockNetwork.Arithmetic
