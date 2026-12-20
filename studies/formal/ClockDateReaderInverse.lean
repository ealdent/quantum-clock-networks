import Formal.ClockScheduleGapOrder

/-!
Use twice the inverse of identity plus the sum of the proposed supports. The shift by identity makes the inverse well-defined on the entire space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}


def factor (A : Mat Z) := (1+A)⁻¹ + (1+A)⁻¹

theorem regular (a : A.PosSemidef) : (1+A).PosDef :=
  Matrix.PosDef.one.add_posSemidef a

theorem side (a : A.PosSemidef) :
    (1+A) * (1+A)⁻¹ = 1 ∧ (1+A)⁻¹ * (1+A) = 1 := by
  have t : IsUnit (1+A).det := isUnit_iff_ne_zero.mpr (regular a).det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv _ t,Matrix.nonsing_inv_mul _ t⟩

theorem left (a : A.PosSemidef) : A * (1+A)⁻¹ = 1-(1+A)⁻¹ := by
  have t := (side a).1
  rw [add_mul,one_mul] at t
  exact eq_sub_of_add_eq' t

theorem right (a : A.PosSemidef) : (1+A)⁻¹ * A = 1-(1+A)⁻¹ := by
  have t := (side a).2
  rw [mul_add,mul_one] at t
  exact eq_sub_of_add_eq' t

theorem herm (a : A.PosSemidef) : (factor A).IsHermitian :=
  (regular a).inv.isHermitian.add (regular a).inv.isHermitian

theorem commute (a : A.PosSemidef) (h : Commute H A) : Commute H (factor A) := by
  have t := (Commute.one_right H).add_right h
  have z : Commute H (1+A)⁻¹ := by
    show H * _ = _ * H
    calc
      _ = ((1+A)⁻¹ * (1+A)) * H * (1+A)⁻¹ := by rw [(side a).2,one_mul]
      _ = (1+A)⁻¹ * H * ((1+A) * (1+A)⁻¹) := by
        rw [mul_assoc _ (1+A) H,← t.eq,mul_assoc,mul_assoc,mul_assoc]
      _ = _ := by rw [(side a).1,mul_one]
  exact z.add_right z

end ClockNetwork.DateReader
