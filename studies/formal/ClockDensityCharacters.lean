import Formal.ClockFiniteDialResult

/-!
Exponentials with a finite set of distinct real frequencies have
an exact averaging rule extracting any one coefficient. Translate
the rule to start at an arbitrary time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
open FiniteDial
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

theorem mod_one (x t : ℝ) : ‖rotation x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem add (x y t : ℝ) : rotation (x+y) t = rotation x t * rotation y t := by
  simp only [rotation,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem sub (x y t : ℝ) : rotation (x-y) t = rotation x t * rotation (-y) t := by
  rw [sub_eq_add_neg,add]

theorem power (x t : ℝ) (n : ℕ) : rotation x t ^ n = rotation (n*x) t := by
  rw [rotation,rotation,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sum (u : Y → ℝ) (t : ℝ) :
    rotation (∑ i, u i) t = ∏ i, rotation (u i) t := by
  simp only [rotation,sum_mul,Complex.ofReal_sum,Complex.exp_sum]

abbrev Other (i : Y) := { j : Y // j ≠ i }

def offsets (ω : Y → ℝ) (i : Y) (j : Other i) := ω j - ω i

omit [Fintype Y] in
theorem offset_ne (i : Y) (h : Function.Injective ω) (j : Other i) :
    offsets ω i j ≠ 0 := sub_ne_zero.mpr (h.ne j.property)

end ClockNetwork.Density
