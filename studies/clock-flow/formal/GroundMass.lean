import ClockFlow.GroundInverse

/-! Test an arbitrary normalized slice Z. Its overlap with the
blank X is scalar, as it is for any two register directions. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y Z : Matrix J I ℂ} {c : ℂ}

def mass (G : Obs J) (Z : Matrix J I ℂ) := trace (Zᴴ * G * Z)
def size (I : Type*) [Fintype I] := (Fintype.card I : ℂ)
def rest (c : ℂ) := 1 - conj c * c

omit [DecidableEq I] in
theorem corner (Z T : Matrix J I ℂ) :
    trace (Zᴴ * T * (Tᴴ * Z)) = trace ((Zᴴ*T)ᴴ * (Zᴴ*T)) := by
  rw [trace_mul_comm,conjTranspose_mul,conjTranspose_conjTranspose]

omit [Fintype I] in
theorem scalar_overlap (h : Xᴴ * Z = c • (1 : Obs I)) :
    Zᴴ * X = conj c • (1 : Obs I) := by
  rw [← show (Xᴴ * Z)ᴴ = Zᴴ * X by simp,h,conjTranspose_smul,conjTranspose_one]
  rfl

theorem cross_trace (h : Xᴴ * Z = c • (1 : Obs I)) (a : trace (Zᴴ * Y) = 0) :
    2*mass (plane X Y) Z = (conj c*c)*size I + trace ((Zᴴ * Y)ᴴ * (Zᴴ * Y)) := by
  have d : trace (Yᴴ*Z) = 0 := by
    rw [← show (Zᴴ*Y)ᴴ=Yᴴ*Z by simp,trace_conjTranspose,a,star_zero]
  rw [mass,plane,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    ← mul_assoc,show (2:ℂ)*(1/2) = 1 by norm_num,one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (Zᴴ * (X+Y)),conjTranspose_add,Matrix.mul_add,Matrix.add_mul Xᴴ Yᴴ,
    scalar_overlap h,h]
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  simp only [trace_add,trace_smul,smul_eq_mul,a,d,mul_zero,zero_add,add_zero]
  rw [corner]
  simp [size,mul_assoc]

omit [Fintype I] in
theorem rest_square (u : Xᴴ*X=1) (v : Zᴴ*Z=1) (h : Xᴴ*Z=c • (1 : Obs I)) :
    (Z-c • X)ᴴ * (Z-c • X) = rest c • (1 : Obs I) := by
  rw [conjTranspose_sub,conjTranspose_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,v,Matrix.mul_smul,scalar_overlap h,Matrix.smul_mul,h,
    Matrix.smul_mul,Matrix.mul_smul,u,← starRingEnd_apply]
  unfold rest
  module

omit [Fintype I] [DecidableEq I] in
theorem rest_overlap (u : Xᴴ*Y=0) (c : ℂ) (Z : Matrix J I ℂ) :
    (Z-c • X)ᴴ * Y = Zᴴ * Y := by
  rw [conjTranspose_sub,conjTranspose_smul,Matrix.sub_mul,Matrix.smul_mul,u,
    smul_zero,sub_zero]

end ClockFlow.GroundRelation
