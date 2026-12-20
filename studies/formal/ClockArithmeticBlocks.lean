import Formal.ClockArithmeticLevels

/-!
Index the six families by the disjoint root intervals. These lists
are shared with the clock spectrum and its ordered gaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

open Spectrum

abbrev idx0 := Compressed.row0

theorem valid0 : ∀ j, poly (levels (idx0 j)) 0 = 0 := by
  intro j
  fin_cases j
  · exact r6.zero
  · exact r15.zero
  · exact r22.zero

theorem inj0 : Function.Injective idx0 := by unfold Function.Injective;decide

abbrev idx1 := Compressed.row1

theorem valid1 : ∀ j, poly (levels (idx1 j)) 1 = 0 := by
  intro j
  fin_cases j
  · exact r1.zero
  · exact r17.zero
  · exact r23.zero

theorem inj1 : Function.Injective idx1 := by unfold Function.Injective;decide

abbrev idx2 := Compressed.row2

theorem valid2 : ∀ j, poly (levels (idx2 j)) 2 = 0 := by
  intro j
  fin_cases j
  · exact r2.zero
  · exact r8.zero
  · exact r13.zero
  · exact r18.zero
  · exact r24.zero

theorem inj2 : Function.Injective idx2 := by unfold Function.Injective;decide

abbrev idx3 := Compressed.row3

theorem valid3 : ∀ j, poly (levels (idx3 j)) 3 = 0 := by
  intro j
  fin_cases j
  · exact r3.zero
  · exact r9.zero
  · exact r14.zero
  · exact r19.zero
  · exact r25.zero

theorem inj3 : Function.Injective idx3 := by unfold Function.Injective;decide

abbrev idx4 := Compressed.row4

theorem valid4 : ∀ j, poly (levels (idx4 j)) 4 = 0 := by
  intro j
  fin_cases j
  · exact r4.zero
  · exact r10.zero
  · exact r20.zero
  · exact r26.zero

theorem inj4 : Function.Injective idx4 := by unfold Function.Injective;decide

abbrev idx5 := Compressed.row5

theorem valid5 : ∀ j, poly (levels (idx5 j)) 5 = 0 := by
  intro j
  fin_cases j
  · exact r5.zero
  · exact r11.zero
  · exact r27.zero

theorem inj5 : Function.Injective idx5 := by unfold Function.Injective;decide

end ClockNetwork.Arithmetic
