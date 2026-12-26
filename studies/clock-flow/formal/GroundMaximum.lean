import ClockFlow.GroundMass

/-! An exact sum-of-squares formula detects every second
register direction of maximal weight. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y Z U : Matrix J I ℂ} {c : ℂ}

def error (Y U : Matrix J I ℂ) (q : ℂ) := q • Y - U * (Uᴴ * Y)

theorem error_square {q : ℂ} (s : conj q = q) (u : Uᴴ*U=q • (1 : Obs I))
    (v : Yᴴ*Y=1) :
    (error Y U q)ᴴ * error Y U q =
      (q*q) • (1 : Obs I) - q • ((Uᴴ*Y)ᴴ*(Uᴴ*Y)) := by
  let T := Uᴴ * Y
  have e : Yᴴ * U = Tᴴ := by simp [T]
  change (q • Y - U*T)ᴴ*(q • Y - U*T) = (q*q) • (1 : Obs I) - q • (Tᴴ*T)
  rw [conjTranspose_sub,conjTranspose_smul,← starRingEnd_apply,s,conjTranspose_mul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,v,
    Matrix.smul_mul,← Matrix.mul_assoc,e,Matrix.mul_smul,Matrix.mul_assoc Tᴴ,
    Matrix.mul_assoc Tᴴ,← Matrix.mul_assoc Uᴴ,u,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul]
  unfold T
  module

theorem residual_identity (h : Images X Y) (z : Zᴴ*Z=1) (x : Xᴴ*Z=c • (1 : Obs I))
    (t : trace (Zᴴ*Y)=0) :
    let D := error Y (Z-c • X) (rest c)
    trace (Dᴴ * D) = rest c * (size I - 2*mass (plane X Y) Z) := by
  intro D
  have s : conj (rest c) = rest c := by simp [rest,mul_comm]
  unfold D
  rw [error_square s (rest_square h.left z x) h.right,rest_overlap h.away,
    trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,cross_trace x t]
  simp only [rest,size,trace_one]
  ring

omit [DecidableEq I] in
theorem sq_zero (M : Matrix J I ℂ) (z : trace (Mᴴ*M)=0) : M=0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp z

theorem alternative (h : Images X Y) (z : Zᴴ*Z=1) (x : Xᴴ*Z=c • (1 : Obs I))
    (t : trace (Zᴴ*Y)=0) (g : 2*mass (plane X Y) Z = size I) :
    Z=c • X ∨ ∃ V : Obs I, Y = (Z-c • X)*V := by
  by_cases n : rest c=0
  · left
    apply sub_eq_zero.mp
    apply sq_zero
    rw [rest_square h.left z x,n,zero_smul,trace_zero]
  right
  have f := residual_identity h z x t
  dsimp only at f
  rw [g,sub_self,mul_zero] at f
  have b := sq_zero _ f
  unfold error at b
  refine ⟨(rest c)⁻¹ • ((Z-c • X)ᴴ*Y),?_⟩
  rw [Matrix.mul_smul,← sub_eq_zero.mp b,inv_smul_smul₀ n]

theorem upper [Nonempty I] (h : Images X Y) (z : Zᴴ*Z=1) (x : Xᴴ*Z=c • (1 : Obs I))
    (t : trace (Zᴴ*Y)=0) :
    (2*mass (plane X Y) Z).re ≤ (size I).re := by
  have n (B : Matrix J I ℂ) := (posSemidef_conjTranspose_mul_self B).trace_nonneg
  have a := n (Z-c • X)
  by_cases p : rest c = 0
  · have k : Z = c • X := by
      apply sub_eq_zero.mp
      apply sq_zero
      rw [rest_square h.left z x,p,zero_smul,trace_zero]
    have v : Zᴴ*Y=0 := by rw [k,conjTranspose_smul,Matrix.smul_mul,h.away,smul_zero]
    have e : conj c * c = 1 := (sub_eq_zero.mp p).symm
    rw [cross_trace x t,e,one_mul,v,Matrix.mul_zero,trace_zero,add_zero]
  have b := n (error Y (Z-c • X) (rest c))
  rw [residual_identity h z x t] at b
  rw [rest_square h.left z x,trace_smul,smul_eq_mul] at a
  have c0 : rest c = ((rest c).re : ℂ) := by
    apply Complex.ext <;> simp [rest,Complex.mul_im,mul_comm]
  have d := (Complex.nonneg_iff.mp b).1
  have gp : 0 < (rest c).re := by
    have w := (Complex.nonneg_iff.mp a).1
    rw [c0,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,trace_one] at w
    have le : 0 ≤ (rest c).re := by
      simp only [Complex.natCast_re,zero_mul,sub_zero] at w
      exact nonneg_of_mul_nonneg_left w (by positivity)
    exact lt_of_le_of_ne le (fun r => p (by rw [c0,← r,Complex.ofReal_zero]))
  rw [c0,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re] at d
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right d gp)

end ClockFlow.GroundRelation
