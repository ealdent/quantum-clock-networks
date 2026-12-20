import Formal.ClockRayFrameRead

/-!
A two-outcome interference test for a unitary and any phase. This is a genuine positive contraction, with a closed form for pure-state inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def detector (V : Mat X) (a : ℂ) :=
  op ((2:ℂ)⁻¹ • (1 : Mat X) + (4:ℂ)⁻¹ • (a • V + (a • V).conjTranspose))

theorem hermitian (V : Mat X) (a : ℂ) : SymmetricOp (detector V a) := by
  apply BinarySign.symmetric
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
    Complex.star_def,map_inv₀,map_inv₀,map_ofNat,map_ofNat,
    add_comm _ (a • V)]

theorem adjoint (V : Mat X) (x : X → ℂ) :
    dot x (V.conjTranspose *ᵥ x) = conj (dot x (V *ᵥ x)) := by
  rw [dual]
  change star x ⬝ᵥ (V.conjTranspose *ᵥ x) = star (V *ᵥ x) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,Matrix.star_mulVec]

theorem answer (V : Mat X) (a : ℂ) (x : X → ℂ) :
    mean (detector V a) x = (weight x + (a * dot x (V *ᵥ x)).re) / 2 := by
  change (dot x (((2:ℂ)⁻¹ • (1 : Mat X) +
    (4:ℂ)⁻¹ • (a • V + (a • V).conjTranspose)) *ᵥ x)).re = _
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.add_mulVec,dot_add_r,dot_scale_r,dot_scale_r,dot_add_r,adjoint,
    Matrix.smul_mulVec,dot_scale_r,dot_self]
  generalize a * dot x (V *ᵥ x) = z
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem contrast_bound (u : BasisChange V) (e : Complex.normSq a = 1) (x : X → ℂ) :
    |(a * dot x (V *ᵥ x)).re| ≤ weight x := by
  have w : weight (V *ᵥ x) = weight x := FrameShell.weight_eq (V:=V) u _
  have h := Readout.cauchy x (V *ᵥ x)
  have m : Complex.normSq (a * dot x (V *ᵥ x)) ≤ weight x * weight x := by
    rw [Complex.normSq_mul,e,one_mul]
    rwa [w] at h
  rw [Complex.normSq_apply] at m
  apply le_of_sq_le_sq _ (weight_nn _)
  rw [sq_abs]
  nlinarith [sq_nonneg (a * dot x (V *ᵥ x)).im]

theorem legal (u : BasisChange V) (e : Complex.normSq a = 1) :
    Effect (detector V a) := by
  refine ⟨hermitian V a,?_,?_⟩
  · intro x
    rw [answer]
    linarith [(abs_le.mp (contrast_bound u e x)).1]
  intro x
  rw [answer]
  linarith [(abs_le.mp (contrast_bound u e x)).2]

end ClockNetwork.RayFrame
