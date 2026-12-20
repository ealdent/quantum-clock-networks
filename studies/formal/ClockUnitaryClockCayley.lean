import Formal.ClockUnitaryClockPhase

/-!
Use a regular phase to take a Hermitian Cayley transform. Only an ordinary Hermitian matrix spectral theorem will be needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

theorem phase_unit (X : Type) [Fintype X] (h : Complex.normSq z = 1) :
    BasisChange (z • (1:Mat X)) := by
  rw [BasisChange,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
    one_mul,smul_smul,Complex.star_def,← Complex.normSq_eq_conj_mul_self,h,
    Complex.ofReal_one,one_smul]

theorem cross (h : BasisChange U) (e : BasisChange V) :
    (V-U)ᴴ * (Complex.I • (V+U)) = (Complex.I • (V+U))ᴴ * (V-U) := by
  unfold BasisChange at h e
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Complex.star_def,Complex.conj_I,Matrix.mul_smul,Matrix.smul_mul,
    sub_mul,mul_add,mul_add,h,e,add_mul,mul_sub,mul_sub,h,e,neg_smul]
  module

theorem hermitian (k : IsUnit A) (e : Aᴴ * B = Bᴴ * A) (h : H * A = B) :
    H.IsHermitian := by
  obtain ⟨D,t,_⟩ := inverse k
  rw [← h,Matrix.conjTranspose_mul,← mul_assoc] at e
  have p := congrArg (fun M => Dᴴ * M * D) e
  dsimp only at p
  rw [mul_assoc,mul_assoc, t,mul_one,← mul_assoc,← Matrix.conjTranspose_mul,t,
    Matrix.conjTranspose_one,one_mul,mul_assoc,mul_assoc,t,mul_one,
    ← mul_assoc,← Matrix.conjTranspose_mul,t,Matrix.conjTranspose_one,one_mul] at p
  exact p.symm

theorem transform (h : BasisChange U) : ∃ z : ℂ, ∃ H : Mat X, H.IsHermitian ∧
    H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U) := by
  obtain ⟨z,p,k⟩ := regular U
  obtain ⟨D,_,r⟩ := inverse k
  let H := Complex.I • (z • (1:Mat X) + U) * D
  have q : H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U) := by
    unfold H
    rw [mul_assoc,r,mul_one]
  exact ⟨z,H,hermitian k (cross h (phase_unit X p)) q,q⟩

end ClockNetwork.UnitaryClock
