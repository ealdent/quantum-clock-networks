import ClockFlow.MeterReflection
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! An unordered stationary relation between two orthogonal
isometric copies of a data space. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {X Y : Matrix J I ℂ}

def plane (X Y : Matrix J I ℂ) : Obs J :=
  (1/2:ℂ) • ((X+Y) * (X+Y)ᴴ)

def legal (G : Obs J) := G.IsHermitian ∧ G*G=G
def side (X : Matrix J I ℂ) := X*Xᴴ
def balance (G : Obs J) (X : Matrix J I ℂ) :=
  Xᴴ * X = 1 ∧ Xᴴ * G * X = (1/2:ℂ) • (1 : Obs I) ∧
  G * side X * G = (1/2:ℂ) • G

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem unordered (X Y : Matrix J I ℂ) : plane X Y = plane Y X := by
  rw [plane,plane,add_comm X Y]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem plane_herm (X Y : Matrix J I ℂ) : (plane X Y).IsHermitian := by
  unfold plane
  rw [IsHermitian]
  simp

section
omit [DecidableEq J]

omit [Fintype I] in
theorem same_length (h : Images X Y) :
    (X+Y)ᴴ * (X+Y) = (2:ℂ) • (1 : Obs I) := by
  rw [conjTranspose_add,Matrix.add_mul Xᴴ Yᴴ,Matrix.mul_add,Matrix.mul_add,
    h.left,h.right,h.away,h.other,add_zero,zero_add,two_smul]

theorem on_left (h : Images X Y) :
    plane X Y * X = (1/2:ℂ) • (X+Y) := by
  rw [plane,Matrix.smul_mul,Matrix.mul_assoc,conjTranspose_add,Matrix.add_mul Xᴴ Yᴴ,
    h.left,h.other,add_zero,Matrix.mul_one]

theorem on_right (h : Images X Y) :
    plane X Y * Y = (1/2:ℂ) • (X+Y) := by
  rw [plane,Matrix.smul_mul,Matrix.mul_assoc,conjTranspose_add,Matrix.add_mul Xᴴ Yᴴ,
    h.away,h.right,zero_add,Matrix.mul_one]

theorem plane_legal (h : Images X Y) : legal (plane X Y) := by
  refine ⟨plane_herm X Y,?_⟩
  conv_lhs => rhs; rw [plane]
  rw [Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_add,on_left h,on_right h]
  rw [Matrix.add_mul,Matrix.smul_mul,plane]
  module

theorem balanced (h : Images X Y) : balance (plane X Y) X := by
  refine ⟨h.left,?_,?_⟩
  · rw [Matrix.mul_assoc,on_left h,Matrix.mul_smul,Matrix.mul_add,h.left,h.away,add_zero]
  have b : Xᴴ * plane X Y = ((1/2:ℂ) • (X+Y))ᴴ := by
    rw [← on_left h,conjTranspose_mul,(plane_herm X Y).eq]
  rw [side,← Matrix.mul_assoc,Matrix.mul_assoc (plane X Y * X),on_left h,b,
    conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,plane]
  simp

theorem graph_fixed (h : Images X Y) :
    plane X Y * (X+Y) = X+Y := by
  rw [Matrix.mul_add,on_left h,on_right h]
  module

theorem compression (h : Images X Y) : (2:ℂ) • (Yᴴ * plane X Y * X) = (1 : Obs I) := by
  rw [Matrix.mul_assoc,on_left h,Matrix.mul_smul,Matrix.mul_add,h.other,h.right,zero_add]
  module

end

end ClockFlow.GroundRelation
