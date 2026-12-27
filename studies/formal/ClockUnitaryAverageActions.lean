import Formal.ClockUnitaryAverageRisk
import Formal.ClockExchangeReadKeys

/-!
One simultaneous change of basis on two independent inputs. The two-copy transformations are closed under composition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

def BasisChange (U : Mat Z) := U.conjTranspose * U = 1

theorem identity (Z : Type) [Fintype Z] : BasisChange (1 : Mat Z) := by
  simp [BasisChange]

theorem compose (h : BasisChange U) (g : BasisChange A) : BasisChange (U*A) := by
  rw [BasisChange,Matrix.conjTranspose_mul,← mul_assoc,mul_assoc _ U.conjTranspose,
    show U.conjTranspose*U = 1 from h,mul_one]
  exact g

def eye (Z : Type) [Fintype Z] : Mat Z := 1

theorem both (Z Y : Type) [Fintype Z] [Fintype Y] :
    eye (Z × Y) = eye Z ⊗ₖ eye Y := by
  have e {W : Type} [Fintype W] (i j : W) :
      eye W i j = if i = j then 1 else 0 := Matrix.one_apply ..
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : i=k <;> by_cases b : j=l <;>
    simp [e,Matrix.kroneckerMap_apply,a,b]

theorem tensor (h : BasisChange U) {D : Mat Y} (g : BasisChange D) :
    BasisChange (U ⊗ₖ D) := by
  unfold BasisChange at *
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,g]
  exact (both Z Y).symm

theorem tensor_change (U A : Mat Z) (V D : Mat Y) :
    changeBasis (U ⊗ₖ V) (A ⊗ₖ D) = changeBasis U A ⊗ₖ changeBasis V D := by
  simp only [changeBasis,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

def pairs (Z : Type) [Fintype Z] : Set (Mat (Z × Z)) :=
  {R | ∃ U : Mat Z, BasisChange U ∧ R = U ⊗ₖ U}

theorem pair_group (Z : Type) [Fintype Z] : Actions (pairs Z) where
  id := ⟨1,identity Z,both Z Z⟩
  mul := by
    rintro _ ⟨U,h,rfl⟩ _ ⟨V,g,rfl⟩
    exact ⟨U * V,compose h g,(Matrix.mul_kronecker_mul ..).symm⟩
  preserves := by
    rintro _ ⟨U,h,rfl⟩
    exact tensor h h

theorem phase (i : Z) : BasisChange (Matrix.diagonal (ExchangeRead.spot i)) := by
  rw [BasisChange,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  simpa only [Pi.star_apply,Complex.star_def,mul_comm] using
    (unit_cancel (ExchangeRead.unit_spot i) j)

end ClockNetwork.UnitaryAverage
