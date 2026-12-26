import ClockFlow.ControlActions
import Mathlib.Data.Matrix.Basis

/-! Passing to unitary channels removes the global phase. If two
such channels commute, the underlying matrices commute up to a scalar
whose order divides the dimension. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

def channel (U X : Operator I) := U*X*Uᴴ

theorem before (u : U ∈ unitary (Operator I)) : Uᴴ*U=1 :=
  (unitary.mem_iff.mp u).1

theorem after (u : U ∈ unitary (Operator I)) : U*Uᴴ=1 :=
  (unitary.mem_iff.mp u).2

omit [DecidableEq I] in
theorem compose (U V X : Operator I) :
    channel (U*V) X = channel U (channel V X) := by
  simp only [channel,conjTranspose_mul,Matrix.mul_assoc]

theorem same_channel (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (h : ∀ X, channel U X=channel V X) : ∃ z : ℂ, U=z • V := by
  have t (X : Operator I) : Commute X (Vᴴ*U) := by
    have p := congrArg (fun Y => Vᴴ*Y*U) (h X)
    simp only [channel,Matrix.mul_assoc,before u,Matrix.mul_one] at p
    rw [← Matrix.mul_assoc Vᴴ V,before v,Matrix.one_mul] at p
    rw [Commute,SemiconjBy,Matrix.mul_assoc]
    exact p.symm
  obtain ⟨z,b⟩ := mem_range_scalar_of_commute_single (M:=Vᴴ*U) (fun _ _ _ => t _)
  refine ⟨z,?_⟩
  calc
    _ = V*(Vᴴ*U) := by rw [← Matrix.mul_assoc,after v,Matrix.one_mul]
    _ = (Vᴴ*U)*V := (t V).eq
    _ = _ := by rw [← b,scalar_apply,smul_eq_diagonal_mul]

theorem phase_order (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (h : ∀ X, channel U (channel V X) = channel V (channel U X)) :
    ∃ z : ℂ, U*V=z • (V*U) ∧ z ^ Fintype.card I=1 := by
  obtain ⟨z,b⟩ := same_channel ((unitary _).mul_mem u v) ((unitary _).mul_mem v u)
    (fun X => by rw [compose,compose,h])
  have p := congrArg Matrix.det b
  rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,mul_comm U.det] at p
  refine ⟨z,b,mul_right_cancel₀ (mul_ne_zero (det_ne_zero_of_right_inverse (after v))
    (det_ne_zero_of_right_inverse (after u))) ?_⟩
  rw [one_mul]
  exact p.symm

end ClockFlow.Conserving
