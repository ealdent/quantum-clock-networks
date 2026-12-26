import Formal.ClockApparatusSegments

/-!
The even-to-odd matrix element sums four equal edge
contributions. Initialization, the final comparison and
the forbidden words have zero matrix elements.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset
open scoped ComplexConjugate

theorem rule_sum (f : Rule → ℂ) : ∑ a, f a =
    f .initial + f .aFirst + f .bFirst + f .aSecond + f .bSecond +
    f .compare + f .early + f .missingA + f .missingB := by
  rw [show (univ : Finset Rule) =
    {.initial,.aFirst,.bFirst,.aSecond,.bSecond,.compare,.early,.missingA,.missingB} by decide]
  simp
  abel

variable (A B : Family (ZMod d) X) (v w : Flag.Window d → ℂ)

theorem edge_total :
    dot (tests A B (probe A B false v)) (tests A B (probe A B true w)) =
      -2*link v w := by
  let f (s : Bool) (u : Flag.Window d → ℂ) (p : Choice d) :=
    Offset.residual A B p (row (probe A B s u) p)
  have g : dot (tests A B (probe A B false v)) (tests A B (probe A B true w)) =
      ∑ p, ∑ l, dot (f false v p l) (f true w p l) := by
    rw [dot,Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [g,sum_eq_single (0,0)]
  · have zero (u : Device d X → ℂ) : dot 0 u = 0 ∧ dot u 0 = 0 := by simp [dot]
    have neg (u z : Device d X → ℂ) :
        dot (-u) z = -dot u z ∧ dot u (-z) = -dot u z := by
      simp [dot]
    rw [rule_sum]
    simp [f,Offset.residual,probe_row,Offset.start,both,onlyA,onlyB,stored,selected,
      first_fixed,second_fixed,(zero _).1,(zero _).2,(neg _ _).1,(neg _ _).2,segment_dot]
    ring
  · intro p _ e
    refine sum_eq_zero fun l _ => ?_
    have r : f false v p l = 0 := by
      cases l <;> simp [f,Offset.residual,probe_row,selected,e,dot]
    rw [r]
    simp [dot]
  simp

end ClockNetwork.Apparatus
