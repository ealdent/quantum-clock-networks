import Formal.ClockThreeSymmetryLetters

/-!
A swap is a Hermitian unitary. A rational complex linear combination of a swap and the identity mixes two letters with both amplitudes nonzero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def flip (i j : Z) := relabel (Equiv.swap i j)

def mix (i j : Z) :=
  (3/5:ℂ) • (1 : Mat Z) + (4*Complex.I/5) • flip i j

omit [Fintype Z] in
theorem adj (i j : Z) : (flip i j).conjTranspose = flip i j := by
  ext x y
  have e : Equiv.swap i j y = x ↔ Equiv.swap i j x = y := by
    constructor <;> intro h <;> rw [← h,Equiv.swap_apply_self]
  simp only [Matrix.conjTranspose_apply,flip,relabel,e]
  split <;> simp

theorem involution (i j : Z) : flip i j * flip i j = 1 := by
  have r := UnitaryAverage.permutation (Equiv.swap i j).injective
  change (flip i j).conjTranspose * flip i j = 1 at r
  rwa [adj] at r

theorem mixing (i j : Z) : BasisChange (mix i j) := by
  rw [BasisChange,mix,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,adj,add_mul,mul_add,mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,involution,smul_smul,
    Complex.star_def,map_div₀,map_mul,map_ofNat,Complex.conj_I]
  have c : (4*Complex.I/5)* -(4*Complex.I/5) = (16/25:ℂ) := by
    linear_combination (-16/25:ℂ) * Complex.I_mul_I
  rw [mul_neg,neg_div,c]
  module

end ClockNetwork.ThreeSymmetry
