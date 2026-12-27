import Formal.ClockLampReturnPeak

/-!
Signed lamp contrast for the calibrated stationary pair.
At a nonzero coupling it reaches one exactly at the origin
and can never reach minus one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Arithmetic
variable {α β : ℂ}

structure Calibrated (α β : ℂ) (a : ℝ) : Prop extends Setting α β where
  coupling : a ≠ 0
  light : response 1 1 a 0 = 1
  dark : response α β a 0 = 0

def difference (α β : ℂ) (a t : ℝ) := response 1 1 a t - response α β a t

namespace Calibrated

variable (C : Calibrated α β a)
include C

theorem mass : ∑ i, LampLimit.mass i = 1 := total C.light

theorem lit : response 1 1 a t = 1 ↔ t = 0 := by
  simpa using (peak (t:=t) C.mass C.coupling (map_one _) (map_one _))

theorem unlit : response α β a t < 1 := by
  refine lt_of_le_of_ne (at_most C.mass C.first C.second) fun e => ?_
  have l := ((peak C.mass C.coupling C.first C.second).mp e).1
  rw [l,C.dark] at e
  norm_num at e

theorem range (t : ℝ) : -1 < difference α β a t ∧ difference α β a t ≤ 1 := by
  have b : 0 ≤ response 1 1 a t := Complex.normSq_nonneg _
  have d : 0 ≤ response α β a t := Complex.normSq_nonneg _
  have g : response 1 1 a t ≤ 1 := at_most C.mass (map_one _) (map_one _)
  unfold difference
  constructor <;> linarith [C.unlit (t:=t)]

theorem marker : difference α β a t = 1 ↔ t = 0 := by
  unfold difference
  constructor
  · intro e
    apply C.lit.mp
    have p : 0 ≤ response α β a t := Complex.normSq_nonneg _
    have l : response 1 1 a t ≤ 1 := at_most C.mass (map_one _) (map_one _)
    linarith
  rintro rfl
  rw [C.light,C.dark,sub_zero]

theorem perfect : |difference α β a t| = 1 ↔ t = 0 := by
  rw [← C.marker]
  rcases le_total 0 (difference α β a t) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  constructor <;> intro <;> linarith [(C.range t).1]

end Calibrated

end ClockNetwork.LampReturn
