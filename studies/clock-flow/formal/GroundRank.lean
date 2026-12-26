import ClockFlow.GroundChoice

/-! A rank count replaces the second projection identity.
Only the data state conditioned on a register ray is tested. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Obs J} {X Y : Matrix J I ℂ}

omit [DecidableEq J] in
theorem plane_rank (h : Images X Y) : trace (plane X Y) = size I := by
  rw [plane,trace_smul,trace_mul_comm,same_length h,trace_smul,trace_one,size]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem contained (g : legal G) {P : Obs J} (p : legal P) (le : G * P = P)
    (t : trace G = trace P) : G=P := by
  have r : P * G = P := by simpa [g.1.eq,p.1.eq] using congrArg Matrix.conjTranspose le
  apply sub_eq_zero.mp
  apply sq_zero
  rw [conjTranspose_sub,g.1.eq,p.1.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    le,g.2,p.2,r,sub_self,sub_zero,trace_sub,t,sub_self]

theorem rank_test (g : legal G) (x : Xᴴ * X = 1) :
    balance G X ↔ trace G = size I ∧ Xᴴ * G * X = (1/2:ℂ) • (1 : Obs I) := by
  constructor
  · intro b
    exact ⟨(congrArg trace (rebuild g b).symm).trans (plane_rank (partner_iso g b)),b.2.1⟩
  rintro ⟨t,a⟩
  have e : Images X (partner G X) := by
    refine ⟨x,?_,?_⟩
    · rw [partner,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (flipSide G)ᴴ,
        (invertible G g).1,Matrix.one_mul,x]
    rw [partner,← Matrix.mul_assoc,flipSide,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,a,x]
    module
  have k : X+partner G X = (2:ℂ) • (G*X) := by
    rw [partner,flipSide,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
    abel
  have l : G * plane X (partner G X) = plane X (partner G X) := by
    rw [plane,k,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_smul,
      ← Matrix.mul_assoc,g.2]
  exact (contained g (plane_legal e) l (t.trans (plane_rank e).symm)).symm ▸ balanced e

end ClockFlow.GroundRelation
