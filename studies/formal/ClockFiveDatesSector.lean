import Formal.ClockLastFormTwo

/-!
Fourier projectors for any third-order unitary on the input space. They allow a second test following the phase-one outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

structure Third (U : Mat X) : Prop where
  cube : U*U*U = 1
  adj : Uᴴ = U*U

def sector (U : Mat X) (z : ℂ) :=
  (3:ℂ)⁻¹ • ((1 : Mat X) + z • U + conj z • (U*U))

theorem hermitian (h : Third U) (z : ℂ) : (sector U z).IsHermitian := by
  have b : (U*U)ᴴ = U := by rw [← h.adj,Matrix.conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian sector
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,b,h.adj]
  simp only [Complex.star_def,map_inv₀,map_ofNat,starRingEnd_self_apply]
  rw [add_right_comm]

theorem eigen (h : Third U) (p : CycleProbe.Root z) : U * sector U z = conj z • sector U z := by
  rw [sector,Matrix.mul_smul,mul_add,mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,
    ← mul_assoc,h.cube,smul_comm (conj z),smul_add (conj z),smul_add (conj z),
    smul_smul (conj z),smul_smul (conj z),p.2,mul_comm (conj z) z,p.1,one_smul]
  module

theorem projects (h : Third U) (p : CycleProbe.Root z) : sector U z * sector U z = sector U z := by
  conv_lhs => lhs; rw [sector]
  rw [Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc,eigen h p,Matrix.mul_smul,eigen h p,smul_smul,smul_smul,p.1,p.2,
    one_smul,smul_smul,p.1,one_smul]
  module

theorem complete (U : Mat X) :
    sector U 1 + sector U omega + sector U (conj omega) = 1 := by
  simp only [sector,map_one,starRingEnd_self_apply]
  rw [CycleMaximum.combine]
  module

theorem nonnegative (h : Third U) (p : CycleProbe.Root z) : Effect (op (sector U z)) :=
  Storage.yes_effect (CycleProbe.projection (hermitian h _) (projects h p))

theorem conserved {A : Mat X} (h : Commute A U) (z : ℂ) : Commute A (sector U z) :=
  (((Commute.one_right _).add_right (h.smul_right _)).add_right
    ((h.mul_right h).smul_right _)).smul_right _

end ClockNetwork.FiveDates
