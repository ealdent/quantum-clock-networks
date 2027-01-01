import ClockFlow.OrbitInverse

/-! Initial and final complements for a partially specified isometry. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}

def isPart (V : Operator I) := V*Vᴴ*V=V

def defect (V : Operator I) := 1-V*Vᴴ

omit [DecidableEq I] in
theorem isPart.adj (v : isPart V) : isPart Vᴴ := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,isPart]
    using congrArg Matrix.conjTranspose (show V*Vᴴ*V=V from v)

theorem defect_here (h : V ∈ central S) (s : selfClosed S) : defect V ∈ central S :=
  (central S).sub_mem (central_one S) (central_mul h (central_adj s h))

theorem defect_herm (V : Operator I) : (defect V)ᴴ = defect V := by
  simp [defect]

theorem isPart.left_zero (v : isPart V) : defect V * V=0 := by
  rw [defect,Matrix.sub_mul,Matrix.one_mul,show V*Vᴴ*V=V from v,sub_self]

theorem isPart.right_zero (v : isPart V) : Vᴴ * defect V=0 := by
  simpa only [conjTranspose_mul,defect_herm,conjTranspose_zero]
    using congrArg Matrix.conjTranspose v.left_zero

theorem isPart.idempotent (v : isPart V) : defect V * defect V = defect V := by
  calc
    _ = defect V * (1-V*Vᴴ) := rfl
    _ = _ := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,v.left_zero,
      Matrix.zero_mul,sub_zero]

theorem defect_sum (V : Operator I) : Vᴴ*V + defect Vᴴ=1 := by
  rw [defect,conjTranspose_conjTranspose,add_sub_cancel]

end ClockFlow.Conserving
