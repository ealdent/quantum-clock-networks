import Formal.ClockDateReaderInverse

/-!
Two positive remainders control the construction. The first completes the probability sum. The second controls the error on each input state.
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


theorem complement (a : A.PosSemidef) :
    (1-factor A*A*factor A).PosSemidef := by
  have z : factor A*A = 1+1-factor A := by
    rw [factor,add_mul,right a]
    abel
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-factor A)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(herm a).eq] at h
  rw [z,show 1-(1+1-factor A)*factor A = (1-factor A)*(1-factor A) by noncomm_ring]
  exact h

theorem tangent (a : A.PosSemidef) :
    (factor A+factor A+A-(1+1+1)).PosSemidef := by
  have h := (regular a).inv.posSemidef.mul_mul_conjTranspose_same (1-A)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,a.isHermitian.eq] at h
  suffices e : factor A+factor A+A-(1+1+1) = (1-A)*(1+A)⁻¹*(1-A) by rwa [e]
  rw [sub_mul,one_mul,left a,mul_sub,mul_one,sub_mul,sub_mul,right a,one_mul,factor]
  abel

theorem piece (a : A.PosSemidef) (b : B.PosSemidef) :
    (factor A*B*factor A).PosSemidef := by
  simpa only [(herm a).eq] using b.mul_mul_conjTranspose_same (factor A)

theorem centered (a : A.PosSemidef) (b : B.PosSemidef) :
    ((factor A-1)*B*(factor A-1)).PosSemidef := by
  have z := b.mul_mul_conjTranspose_same (factor A-1)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(herm a).eq] at z
  exact z

end ClockNetwork.DateReader
