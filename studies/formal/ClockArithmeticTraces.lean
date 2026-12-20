import Formal.ClockArithmeticCenter

/-!
In the order used for the energy coordinates, Vieta’s sums are
8, 8, 12, 13, 11 and 8. A constant block contributes only its trace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum

theorem trace0 : (∑ j, (levels ∘ idx0) j) = ((8:ℤ):ℝ) := by
  simpa [levels,idx0,Compressed.row0,Fin.sum_univ_succ,add_assoc] using roots0.2.1

theorem trace1 : (∑ j, (levels ∘ idx1) j) = ((8:ℤ):ℝ) := by
  simpa [levels,idx1,Compressed.row1,Fin.sum_univ_succ,add_assoc] using roots1.2.1

theorem trace2 : (∑ j, (levels ∘ idx2) j) = ((12:ℤ):ℝ) := by
  simpa [levels,idx2,Compressed.row2,Fin.sum_univ_succ,add_assoc] using roots2.2.1

theorem trace3 : (∑ j, (levels ∘ idx3) j) = ((13:ℤ):ℝ) := by
  simpa [levels,idx3,Compressed.row3,Fin.sum_univ_succ,add_assoc] using roots3.2.1

theorem trace4 : (∑ j, (levels ∘ idx4) j) = ((11:ℤ):ℝ) := by
  simpa [levels,idx4,Compressed.row4,Fin.sum_univ_succ,add_assoc] using roots4.2.1

theorem trace5 : (∑ j, (levels ∘ idx5) j) = ((8:ℤ):ℝ) := by
  simpa [levels,idx5,Compressed.row5,Fin.sum_univ_succ,add_assoc] using roots5.2.1

theorem const_blend {n : ℕ} {c : Fin n → ℤ} (s : Constant c) (a : Fin n)
    {y : Fin n → ℝ} {b : ℤ} (h : ∑ i, y i = (b:ℝ)) :
    blend y c = (b:ℝ) * (c a:ℝ) := by
  rw [← h,sum_mul]
  exact sum_congr rfl fun i _ => by rw [s i a]

end ClockNetwork.Arithmetic
