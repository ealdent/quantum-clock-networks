import Formal.ClockUniversalPrivate

/-!
A sharp private setting acts diagonally on cells.
For a uniform superposition, the same ready slice can
mix every pair of values with matrix element minus 1/d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (i : Bool) (x y : ZMod d) (l : Flags)
theorem sharp_pin (z : ZMod d) :
    Offset.pin (Meter.ket z) (Meter.ket x) =
      if x=z then 0 else Meter.ket x := by
  rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply,Flag.basis_dot]
  by_cases h : x=z <;> simp [Meter.ket,h]

theorem flat_pin (z : ZMod d) :
    Offset.pin (Offset.flat d) (Meter.ket x) z = Meter.ket x z - 1/d := by
  rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply,
    ← dual (Meter.ket x) _,Flag.basis_dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Offset.flat,Offset.flat,amp_real,amp_norm]

theorem basis_term (z : ZMod d) :
    sourceTerm i (Meter.ket z) (cell A B (arrange i x y) l) =
    if Offset.ready i l ∧ x ≠ z then cell A B (arrange i x y) l else 0 := by
  rw [wire_cell A B i x y l _ (ket_unit _),sharp_pin]
  by_cases a : Offset.ready i l <;> by_cases b : x=z <;>
    simp [a,b,Meter.ket,ite_smul]

theorem flat_term (e : Offset.ready i l) :
    sourceTerm i (Offset.flat d) (cell A B (arrange i x y) l) =
    cell A B (arrange i x y) l - (1/(d:ℂ)) • ∑ z, cell A B (arrange i z y) l := by
  rw [wire_cell A B i x y l _ flat_unit,if_pos e]
  simp only [flat_pin,sub_smul,sum_sub_distrib,smul_sum]
  simp [Meter.ket,ite_smul]

end ClockNetwork.Universal
