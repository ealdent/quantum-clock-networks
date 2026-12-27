import Formal.ClockRepeatDateAlgebra

/-!
The positive spectral projection of the normalized signed sum is a fixed conserving detector. The normalization is forced by the cubic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def scale : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) / 8
def signed (X : Type) (h : Equiv.Perm I → ℂ) := scale • action X h
def positive (A : Mat X) := (2:ℂ)⁻¹ • (A*A+A)
def test (X : Type) [Fintype X] (h : Equiv.Perm I → ℂ) := op (positive (signed X h))

theorem normalization : scale * scale = -1/32 := by
  have l : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [scale]
  linear_combination (Real.sqrt 2 : ℂ)^2 / 64 * Complex.I_sq - 1/64 * l

theorem symmetric (a : Rule h d) (X : Type) [Fintype X] : (signed X h).IsHermitian := by
  have y : conj scale = -scale := by
    simp only [RepeatDate.scale,map_div₀,map_mul,map_neg,Complex.conj_I,
      Complex.conj_ofReal,map_ofNat]
    ring
  rw [Matrix.IsHermitian,signed,Matrix.conjTranspose_smul,Complex.star_def,y,skew a,
    neg_smul,smul_neg,neg_neg]

theorem square (a : Rule h d) (X : Type) [Fintype X] :
    signed X h * signed X h = (-1/32:ℂ) • action X d := by
  rw [signed,Matrix.smul_mul,Matrix.mul_smul,smul_smul,normalization,multiply,a.square]

theorem order (a : Rule h d) (X : Type) [Fintype X] :
    signed X h * signed X h * signed X h = signed X h := by
  rw [square a,← a.square,← multiply,signed,Matrix.smul_mul,Matrix.mul_smul,
    cubic a,smul_smul,smul_smul]
  congr 1
  ring

theorem projection (e : A.IsHermitian) (p : A*A*A=A) :
    Storage.Sharp (op (positive A)) := by
  apply CycleProbe.projection
  · simp only [Matrix.IsHermitian,positive,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add,Matrix.conjTranspose_mul,e.eq,Complex.star_def,
      map_inv₀,map_ofNat]
  rw [positive,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,mul_add,← mul_assoc,p,
    ← mul_assoc,p]
  module

theorem allowed (a : Rule h d) (X : Type) [Fintype X] : Fits (test X h) := by
  refine ⟨Storage.yes_effect (projection (symmetric a X) (order a X)),fun A => ?_⟩
  have b := (conserved h A).smul_right scale
  rw [test,BinarySign.matrix]
  exact ((b.mul_right b).add_right b).smul_right _

end ClockNetwork.RepeatDate
